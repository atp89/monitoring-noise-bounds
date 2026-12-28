module
public import Solution.Product

@[expose] public section

namespace Gains
set_option maxHeartbeats 3200000
-- Local determinant loss. Mixed covariances a,b are fixed in the native units.
-- u=λ_A x, w=λ_B y, x y=z² at the weak setting. Ratio R is positive.
def loss (a b u w z : ℝ) : ℝ :=
    (a+u-(b+w))^2+((a+u)*(b+w)-z^2+1)^2

def spectrum (x y e f p q d : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 1 ≤ p*x-e^2 ∧ 1 ≤ q*y-f^2 ∧ d=(p+y)*(q+x)-(e+f)^2

theorem localLoss (x y z a b u w p q d : ℝ)
    (hz : 0 < z) (eq : z^2=x*y) (S : spectrum x y (a+u) (b+w) p q d) :
    loss a b u w z ≤ (d-4)*z^2 := by
  obtain ⟨hx,hy,hp,hq,D⟩ := S
  have h := (Product.squeeze x y z p q (a+u) (b+w) d ((p+q+x+y)/2)
    hx hy hz eq hp hq D (by ring)).1
  unfold loss
  linarith only [h]

end Gains
