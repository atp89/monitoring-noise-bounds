module
public import Solution.Restricted
public import Solution.Product

@[expose] public section

namespace Assembly
set_option maxHeartbeats 4800000
-- A one-setting real covariance, with no background. e,f are the two cross terms.
def AtCap (z e f V E : ℝ) : Prop :=
  ∃ x y p r d : ℝ, 0 < x ∧ 0 < y ∧ z^2=x*y ∧ 1 ≤ p*x-e^2 ∧ 1 ≤ r*y-f^2 ∧
     d=(p+y)*(r+x)-(e+f)^2 ∧ 2*V=p+r+x+y ∧ d ≤ 4+E^2

theorem diskFromCap (z e f V E : ℝ) (hz : 0 < z) (he : 0 < E) (cap : AtCap z e f V E) :
    (1+|(e+f)/2|^2-((e-f)/2)^2-z^2)^2+4*((e-f)/2)^2 ≤ (E*z)^2 ∧
    2*z-E ≤ V := by
  obtain ⟨x,y,p,r,d,hx,hy,eq,px,ry,D,W,bd⟩ := cap
  obtain ⟨a,b,_⟩ := Product.squeeze x y z p r e f d V hx hy hz eq px ry D W
  have sq : (e-f)^2+(1+e*f-z^2)^2 ≤ (E*z)^2 := by
    linarith only [a,mul_le_mul_of_nonneg_right bd (sq_nonneg z)]
  constructor
  · rw [sq_abs]
    linarith only [sq]
  · have l := Frontier.upper (-(1+e*f-z^2)) (E*z) (by positivity)
      (by linarith only [sq,sq_nonneg (e-f)])
    apply le_of_mul_le_mul_right _ hz
    linarith only [b,l]

-- With fixed affine cross terms, slopes u,v satisfy u*v=g_A*g_B*z^2.
theorem endpointBound (E z a b u v V W : ℝ) (he : 0 < E) (es : E ≤ 1/5)
    (hz : 0 < z) (prod : u*v ≤ z^2)
    (weak : AtCap z (a+u) (b+v) V E)
    (strong : AtCap (4*z) (a+4*u) (b+4*v) W E) :
    3/E+13*E/12 ≤ W := by
  have l := (diskFromCap _ _ _ _ _ hz he weak).1
  obtain ⟨h,tr⟩ := diskFromCap _ _ _ _ _ (by positivity) he strong
  have link := Restricted.slope (a+u) (b+v) (a+4*u) (b+4*v) z (by linarith only [prod])
  rw [show E*(4*z) = 4*E*z by ring, show (4*z)^2=16*z^2 by ring] at h
  have k := Restricted.restrictedZ _ _ _ _ _ _ he es hz (abs_nonneg _) l h link
  exact Restricted.restrictedV E z W he k (by linarith only [tr])

theorem equalInput (z e E : ℝ) (hz : 0 < z)
    (a : -E*z ≤ Frontier.F e z) (b : Frontier.F e z ≤ E*z) :
    ∃ p q : ℝ, 1 ≤ p*z-e^2 ∧ 1 ≤ q*z-e^2 ∧
      2*(2*z+Frontier.F e z/z)=p+q+z+z ∧ (p+z)*(q+z)-(e+e)^2 ≤ 4+E^2 := by
  let p := (1+e^2)/z
  have floor : p*z=1+e^2 := div_mul_cancel₀ _ hz.ne'
  have trace : 2*z+Frontier.F e z/z = p+z := by
    unfold Frontier.F
    dsimp [p]
    field_simp
    ring
  refine ⟨p,p,by linarith,by linarith,by linarith,?_⟩
  have aux : ((p+z)^2-(2*e)^2)*z^2=4*z^2+(Frontier.F e z)^2 := by
    unfold Frontier.F
    linear_combination (p*z+1+e^2+2*z^2)*floor
  apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
  linarith only [aux,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

end Assembly
