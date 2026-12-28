"""Reproduce the two trace minima and the record-law examples with Python 3."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q

getcontext().prec = 70
m = D("1.001")
E = 2 * (m*m - 1).sqrt()
assert 52325 * E**2 <= 464 and 5*E <= 1
V = (4 + 25*E**2 + (16 + 1160*E**2 + 289*E**4).sqrt()) / (8*E)
s = (E*V - E**2 - 1).sqrt()
Z = (1+s*s) / (8*E)
U = 9*(1+s*s) / (16*s)
z = 3*(1+25*E**2/36) / (8*E)
tol = D('1e-56')

for name, power, slope, shift, minimum in (
    ("Unrestricted", Z, U, s, V),
    ("Gain product at most one", z, z, 5*E/6, 3/E+13*E/12),
):
    for i in range(3001):
        k = 1+D(i)/1000
        w, e = k*power, k*slope-shift
        p = (1+e*e)/w
        assert abs(p*w-e*e-1) <= tol
        half_trace = p+w
        determinant = half_trace**2 - (2*e)**2
        assert 4-tol <= determinant <= 4*m*m+tol
        if k in ((1, 2, 4) if slope != power else (1, 4)):
            assert abs(determinant - 4*m*m) <= tol
    assert abs(half_trace-minimum) <= tol
    print(f"{name}   V(4) = {minimum:.10f}   gain = {slope/power:.10f}")

# Equal remote powers give scalar covariance matrices at zero gain.
def readout(w):
    return (w+1/w)/2

powers = (Q(1, 2), Q(1), Q(1, 4))
for j in range(1001):
    a = Q(j, 1000)
    p, q = (a, 1-a, 0), (a, 0, 1-a)
    X = sum(b*readout(w) for b, w in zip(p, powers))
    Y = sum(b*readout(4*w) for b, w in zip(q, powers))
    overlap = sum(map(min, p, q))
    decision = sum(map(max, p, q))/2
    assert X == Y == 1+overlap/4 and decision == 1-a/2
    if a == Q(1, 250):
        assert X == Q(1001, 1000) and decision == Q(499, 500)
        print(f"Zero gain   overlap = {overlap}   decision = {decision}")

for w in (Q(12), Q(48)):
    trace_half = 2*w+1/w
    n2 = (trace_half**2-4*w*w)/4
    assert n2 == 1+1/(4*w*w) <= Q(1001, 1000)**2
    print(f"Unit gain   w = {w}   V = {trace_half}   N^2 = {n2}")
print("Two grids of 3,001 settings and 1,001 probability pairs passed.")
