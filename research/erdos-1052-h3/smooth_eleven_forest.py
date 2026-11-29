from array import array
from fractions import Fraction
from functools import cache
from heapq import heappop, heappush
from math import gcd, isqrt, prod
from sys import argv


def smallest_factors(limit):
    factors = array("I", [0]) * (limit + 2)
    for p in range(2, isqrt(limit + 1) + 1):
        if factors[p] == 0:
            for k in range(p * p, limit + 2, p):
                if factors[k] == 0:
                    factors[k] = p
    return factors


def children_of(p, factors):
    children = []
    k = p + 1
    while k > 1:
        q = factors[k] or k
        k //= q
        if q in (2, 11):
            while k % q == 0:
                k //= q
        else:
            if k % q == 0:
                return None
            children.append(q)
    return tuple(children)


def build(limit):
    factors = smallest_factors(limit)
    children = {}
    closures = {}
    for p in range(3, limit + 1, 2):
        if factors[p] or p in (11, 13) or (p not in (3, 5) and p % 3 != 1):
            continue
        child_list = children_of(p, factors)
        if child_list is None:
            continue
        closure = {}
        for q in child_list:
            if q not in closures or q in (5, 61) or q in closure:
                break
            if any(t in closure for t in closures[q]):
                break
            closure.update(closures[q])
            closure[q] = p
        else:
            children[p] = child_list
            closures[p] = closure
    return children, closures


def profile(children, closures, must, forbid=(), fixed_roots=(5, 61)):
    forced_edges = {p: 0 for p in fixed_roots}
    nodes = set(must) | set(fixed_roots)
    for p in tuple(nodes):
        if p not in closures:
            return None
        for q, donor in closures[p].items():
            if q in forced_edges and forced_edges[q] != donor:
                return None
            forced_edges[q] = donor
            nodes.add(q)
    forbidden = set(forbid)
    if nodes & forbidden:
        return None
    allowed = {}
    for p, edges in closures.items():
        if p in forbidden or any(q in forbidden for q in edges):
            continue
        if any(q in forced_edges and forced_edges[q] != donor for q, donor in edges.items()):
            continue
        allowed[p] = children[p]
    return nodes, forced_edges, allowed


@cache
def smooth_terminal_tail(limit):
    # For a smooth terminal q, bound its whole chain by (q+1)/(q-1).
    # Sum the increments and use prod(1+x) <= 1/(1-sum(x)).
    bound = Fraction(0)
    max_odd_exponent = 16
    for b in range(max_odd_exponent + 1):
        u = 1 if b % 2 == 0 else 2
        x = 2**u * 11**b
        while x <= limit + 1:
            x *= 4
            u += 2
        for _ in range(15):
            q = x - 1
            if (b == 0 or gcd(u, b) == 1) and all(q == p or q % p for p in (5, 7, 13, 17, 19, 23, 31)):
                bound += Fraction(2, x - 2)
            x *= 4
            u += 2
        bound += Fraction(8, 3 * (x - 2))
    first = 2 * 11**(max_odd_exponent + 1)
    bound += Fraction(44, 15 * (first - 2))
    return 1 / (1 - bound)


def prime_factor(p):
    return Fraction(p + 1, p)


def repeated_factor_cap():
    return prime_factor(2**22) * prime_factor(11**58)


def envelope(limit, profile_result):
    must, fixed, allowed = profile_result
    suppliers = {q: [] for q in allowed}
    for p, child_list in allowed.items():
        for q in child_list:
            suppliers[q].append(p)
    weight = {}
    for q in reversed(allowed):
        if q in fixed:
            donor = fixed[q]
            prior = weight[donor] if donor else Fraction(1)
        else:
            # Even an arbitrary chain beginning strictly above limit has small mass.
            prior = max(Fraction(limit + 2, limit), max((weight[p] for p in suppliers[q]), default=1))
        weight[q] = prime_factor(q) * prior
    leaves = [q for q, child_list in allowed.items() if not child_list]
    lower = prod(prime_factor(q) for q in must)
    upper = prod(weight[q] for q in leaves) * smooth_terminal_tail(limit)
    return lower, upper, leaves, suppliers, weight


def compatible_profiles(limit, profile_result):
    must, fixed, allowed = profile_result
    optional = [(p, prime_factor(p)) for p in allowed if p not in must]
    suffix = [Fraction(1)] * (len(optional) + 1)
    for i in range(len(optional) - 1, -1, -1):
        suffix[i] = suffix[i + 1] * optional[i][1]
    floor = 2 / repeated_factor_cap()
    escape = Fraction(limit + 2, limit)
    tail = smooth_terminal_tail(limit)
    remainder_bound = tail * escape**len(allowed)

    def visit(i, present, parent, mass):
        if mass > 2 or mass * suffix[i] * remainder_bound < floor:
            return
        if i == len(optional):
            if mass * tail * escape**len(present - parent.keys()) >= floor:
                yield present, mass
            return
        p, weight = optional[i]
        yield from visit(i + 1, present, parent, mass)
        if all(q in present and q not in parent for q in allowed[p]):
            yield from visit(i + 1, present | {p}, parent | dict.fromkeys(allowed[p], p), mass * weight)

    yield from visit(0, must, fixed, prod(prime_factor(p) for p in must))


def independent_supplier_bound(limit, cutoff, profile_result, closures):
    low, occupied, allowed = profile_result
    escape = Fraction(limit + 2, limit)
    weights = {p: prime_factor(p) * escape**(1 - len(child_list))
               for p, child_list in allowed.items() if p > cutoff}
    vertices = [p for p, weight in weights.items() if weight > 1]
    factors = [weights[p] for p in vertices]
    adjacency = [0] * len(vertices)

    # Candidates with different suppliers for the same descendant cannot coexist.
    descendant_suppliers = {}
    for i, p in enumerate(vertices):
        for q, donor in closures[p].items():
            groups = descendant_suppliers.setdefault(q, {})
            groups[donor] = groups.get(donor, 0) | (1 << i)
    for groups in descendant_suppliers.values():
        all_candidates = sum(groups.values())
        for group in groups.values():
            conflicting = all_candidates ^ group
            for i in bit_indices(group):
                adjacency[i] |= conflicting

    @cache
    def maximum(mask):
        if not mask:
            return Fraction(1)
        connected = mask & -mask
        scanned = 0
        while connected != scanned:
            next_nodes = connected ^ scanned
            scanned = connected
            for i in bit_indices(next_nodes):
                connected |= adjacency[i] & mask
        if connected != mask:
            return maximum(connected) * maximum(mask ^ connected)
        i = max(bit_indices(mask), key=lambda i: (adjacency[i] & mask).bit_count())
        without = mask ^ (1 << i)
        if not adjacency[i] & mask:
            return factors[i] * maximum(without)
        return max(maximum(without), factors[i] * maximum(without & ~adjacency[i]))

    return escape**len(low - occupied.keys()) * maximum((1 << len(vertices)) - 1)


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


PREFIX_CUTOFF = 100000000
PREFIXES = (
    (3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1933, 5323, 5503, 8191, 16381, 58321,
     117127, 131071, 215863, 234211, 466567, 468421, 524287, 1048573, 1397761, 1726903,
     2795521, 4194271, 5591041, 20528947, 20610523, 29938303, 33548287, 33554167,
     41057893, 46137211, 75983731, 77948683, 82457407, 92274421),
    (3, 5, 7, 31, 43, 61, 127, 241, 307, 613, 967, 4903, 5323, 5503, 8191, 58321,
     1397761, 2795521, 29860351, 89456671),
)
EXTENSION_CUTOFF = 10**14
PREFIX_EXTENSIONS = (
    (738197503, 16240345087, 42218192383, 982360939933, 2078764168447, 5403928625023,
     16122236370943, 86463597243187),
    (220909567, 2635438591, 21083508727, 336346993663, 1176122534707, 1965081755647, 2414538435583,
     5102209111933, 7024111812607, 7860327022591, 15720654045181, 18259946919103),
)


def possible_prime(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    twos = 0
    while d % 2 == 0:
        d //= 2
        twos += 1
    for a in (2, 3, 5, 7, 11):
        t = pow(a, d, n)
        if t in (1, n - 1):
            continue
        for _ in range(twos - 1):
            t = (t * t) % n
            if t == n - 1:
                break
        else:
            return False
    # Above the verified prefix, passing this filter only retains a candidate.
    return True


def trial_factors(n, primes):
    result = []
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return result


@cache
def trial_primes(cap):
    factors = smallest_factors(cap)
    return tuple(p for p in range(2, cap + 1) if factors[p] == 0)


def checked_prefix(nodes, cutoff=PREFIX_CUTOFF):
    assert len(set(nodes)) == len(nodes) and 3 <= min(nodes) <= max(nodes) <= cutoff
    primes = trial_primes(isqrt(cutoff + 1))
    children = {}
    occupied = {5: 0, 61: 0}
    for p in nodes:
        assert trial_factors(p, primes) == [p]
        assert p in (3, 5) or (p not in (11, 13) and p % 3 == 1)
        child_list = tuple(q for q in trial_factors(p + 1, primes) if q not in (2, 11))
        for q in child_list:
            assert q in nodes and q not in occupied
            occupied[q] = p
        children[p] = child_list
    return children, occupied


def above_prefix(nodes, limit, cutoff=PREFIX_CUTOFF):
    assert cutoff < limit and limit + 1 < 2 * (cutoff + 1)**2
    children, occupied = checked_prefix(nodes, cutoff)
    low_products = [(1, ())]
    for q in sorted(set(nodes) - occupied.keys()):
        low_products.extend([(m * q, qs + (q,)) for m, qs in low_products if 2 * m * q <= limit + 1])
    low_products.sort()
    closures = {}
    higher = []

    def extend(child, used):
        for m, qs in low_products:
            if 2 * child * m > limit + 1:
                break
            if any(q in used for q in qs):
                continue
            z = child * m
            j = 0
            while 2 * z <= limit + 1:
                x = z * (2 if j % 2 == 0 else 4)
                while x <= cutoff + 1:
                    x *= 4
                while x <= limit + 1:
                    p = x - 1
                    if possible_prime(p):
                        heappush(higher, (p, child, qs))
                    x *= 4
                j += 1
                z *= 11

    extend(1, {})
    while higher:
        p, child, qs = heappop(higher)
        if p in closures:
            continue
        linked = dict(closures.get(child, {}))
        for q in qs:
            linked[q] = p
        if child != 1:
            linked[child] = p
        closures[p] = linked
        children[p] = qs if child == 1 else qs + (child,)
        extend(p, linked)
    return (set(nodes), occupied, children), closures


def verify_prefixes(limit):
    tail = smooth_terminal_tail(limit)
    for nodes in PREFIXES:
        extended, closures = above_prefix(nodes, limit)
        low, occupied, graph = extended
        mass, _, leaves, _, weight = envelope(limit, extended)
        upper = mass * tail * prod(weight[q] / prime_factor(q) for q in low - occupied.keys())
        upper *= prod(weight[q] for q in leaves if q > PREFIX_CUTOFF)
        upper = min(upper, mass * tail * independent_supplier_bound(limit, PREFIX_CUTOFF, extended, closures))
        print("verified prefix", len(low), "simple primes", "larger candidates", len(closures))
        print("below two", mass < 2, "upper reaches two without seed correction", 2 <= upper)
        print("product interval (rounded for display)", float(mass), float(upper))


def verify_extensions():
    limit = EXTENSION_CUTOFF
    tail = smooth_terminal_tail(limit)
    for prefix, extra in zip(PREFIXES, PREFIX_EXTENSIONS, strict=True):
        nodes = prefix + extra
        _, occupied = checked_prefix(nodes, limit)
        mass = prod(prime_factor(p) for p in nodes)
        escape = Fraction(limit + 2, limit)**(len(nodes) - len(occupied))
        upper = mass * escape * tail
        assert mass < 2 <= upper
        print("verified extension at", limit, "simple primes", len(nodes))
        print("distance below two", float(2 - mass), "upper excess above two", float(upper - 2))


def main():
    if len(argv) > 1 and argv[1] == "--witness":
        verify_extensions()
        return
    if len(argv) > 1 and argv[1] == "--prefix":
        verify_prefixes(int(argv[2]) if len(argv) > 2 else 10**12)
        return
    outer = int(argv[1]) if len(argv) > 1 else 3000000
    cutoff = int(argv[2]) if len(argv) > 2 else 43998
    children, closures = build(outer)
    small_children = {p: children[p] for p in children if p <= cutoff}
    small_closures = {p: closures[p] for p in small_children}
    tail = smooth_terminal_tail(outer)
    seed_cap = repeated_factor_cap()
    fixed = ({3, 5, 7, 31, 43, 61, 241, 967, 223},
             {3, 5, 7, 31, 43, 61, 241, 967, 307, 613})
    for must in fixed:
        excluded = profile(children, closures, must, {127})
        upper_without_127 = envelope(outer, excluded)[1] * seed_cap
        print("mandatory", sorted(must), "upper without 127", float(upper_without_127))
        if upper_without_127 < 2:
            must = must | {127}
        initial = profile(small_children, small_closures, must)
        count = chain_survivors = survivors = 0
        common = None
        for low, mass in compatible_profiles(cutoff, initial):
            count += 1
            extended = profile(children, closures, low, set(small_children) - low)
            _, _, leaves, _, weight = envelope(outer, extended)
            available_low = low - extended[1].keys()
            upper = mass * tail * seed_cap
            upper *= prod(weight[q] / prime_factor(q) for q in available_low)
            upper *= prod(weight[q] for q in leaves if q > cutoff)
            if not mass <= 2 <= upper:
                continue
            chain_survivors += 1
            upper = min(upper, mass * tail * seed_cap *
                        independent_supplier_bound(outer, cutoff, extended, closures))
            if upper < 2:
                continue
            survivors += 1
            common = low if common is None else common & low
            if "--profiles" in argv[3:]:
                print("surviving optional", sorted(low - must), float(mass), float(upper))
            if survivors == 1:
                print("example profile", sorted(low), float(mass), float(upper))
        print("cutoff", cutoff, "outer", outer, "coarse", count,
              "after chain bounds", chain_survivors, "survivors", survivors)
        print("additional necessary primes", sorted((common or set()) - must))


if __name__ == "__main__":
    main()
