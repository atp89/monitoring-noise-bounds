module
public import Solution.Gains

@[expose] public section

namespace Overlap
set_option maxHeartbeats 4200000
-- A signed two-vector, lifted by a common third coordinate.
theorem triangle (a b x y u v t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x^2+y^2+t^2 ≤ a^2) (k : u^2+v^2+t^2 ≤ b^2) :
    (x-u)^2+(y-v)^2+4*t^2 ≤ (a+b)^2 := by
  have C : (t^2-x*u-y*v)^2 ≤ (a*b)^2 := by
    have d := mul_le_mul h k (by positivity) (sq_nonneg _)
    linarith only [d,sq_nonneg (x*v-y*u),sq_nonneg (t*(x+u)),sq_nonneg (t*(y+v))]
  have q := Product.scalar (a*b) _ (by positivity) C
  linarith only [q,h,k]

-- The normalized noise levels n, m are the positive half square roots of d, D.
theorem meanLaw (x y z a b g h R p q P Q n m : ℝ) (hz : 0 < z)
    (eq : z^2=x*y) (hr : 0 < R) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (weak : Gains.spectrum x y (a+g*x) (b+h*y) p q (4*n^2))
    (strong : Gains.spectrum (R*x) (R*y) (a+R*(g*x)) (b+R*(h*y)) P Q (4*m^2)) :
    4*R+(1-g*h)*(R-1)^2 ≤ R*(n+m)^2 := by
  have l := Gains.localLoss _ _ _ a b (g*x) (h*y) _ _ _ hz eq weak
  have r := Gains.localLoss _ _ (R*z) a b (R*(g*x)) (R*(h*y)) _ _ _ (by positivity)
    (by rw [mul_pow,eq];ring) strong
  unfold Gains.loss at l r
  have T := triangle (2*R*z*n) (2*R*z*m) (R*(a+g*x-(b+h*y)))
    (R*((a+g*x)*(b+h*y)-z^2+1)) (a+R*(g*x)-(b+R*(h*y)))
    ((a+R*(g*x))*(b+R*(h*y))-(R*z)^2+1) (2*R*z) (by positivity) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg R)]) (by linarith only [r])
  have e : z^2-g*x*(h*y) = z^2*(1-g*h) := by rw [eq];ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*R*z^2 by positivity)
  linarith only [T, sq_nonneg ((R-1)*(a+b)),sq_nonneg ((R-1)*(a*b+R*(z^2-g*x*(h*y))-1)),
    congrArg (fun t : ℝ => 4*R*(R-1)^2*t) e]

theorem overlapLaw (p q n m c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (cost : 2*c ≤ n+m) :
    p+q+2*min p q*(c-1) ≤ p*n+q*m := by
  rcases le_total p q with l|l
  · rw [min_eq_left l]
    linarith only [mul_le_mul_of_nonneg_left cost hp,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hm)]
  · rw [min_eq_right l]
    linarith only [mul_le_mul_of_nonneg_left cost hq,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hn)]

end Overlap
