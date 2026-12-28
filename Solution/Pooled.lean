module
public import Solution.Overlap

@[expose] public section

namespace Pooled
set_option maxHeartbeats 3200000
-- S = [[a+b,c],[c,a-b]], lower bound n on half its root determinant.
def Cone (a b c n : ℝ) : Prop := 0 ≤ a ∧ b^2+c^2+4*n^2 ≤ a^2

theorem sample (P Q C n : ℝ) (s : 0 ≤ P+Q) (h : 4*n^2 ≤ P*Q-C^2) :
    Cone ((P+Q)/2) ((P-Q)/2) C n :=
  ⟨by linarith only [s], by linarith only [h]⟩

theorem scale (p a b c n : ℝ) (hp : 0 ≤ p) (h : Cone a b c n) :
    Cone (p*a) (p*b) (p*c) (p*n) :=
  ⟨mul_nonneg hp h.1, by linarith only [mul_le_mul_of_nonneg_left h.2 (sq_nonneg p)]⟩

theorem add (a b c n x y z m : ℝ) (h : Cone a b c n) (k : Cone x y z m) :
    Cone (a+x) (b+y) (c+z) (n+m) := by
  have prod := mul_le_mul h.2 k.2 (by positivity) (sq_nonneg _)
  have dot : (b*y+c*z+4*n*m)^2 ≤ (a*x)^2 := by
    linarith only [prod,sq_nonneg (b*z-c*y),sq_nonneg (2*(b*m-n*y)),sq_nonneg (2*(c*m-n*z))]
  have bound := Product.scalar (a*x) _ (mul_nonneg h.1 k.1) dot
  exact ⟨add_nonneg h.1 k.1,by linarith only [h.2,k.2,bound]⟩

theorem pool {α : Type} (L : List α) (p a b c n : α → ℝ)
    (h : ∀ i ∈ L, 0 ≤ p i ∧ Cone (a i) (b i) (c i) (n i)) :
    Cone (L.map (fun i => p i*a i)).sum (L.map (fun i => p i*b i)).sum
      (L.map (fun i => p i*c i)).sum (L.map (fun i => p i*n i)).sum := by
  induction L with
  | nil => simp [Cone]
  | cons i l ih =>
    obtain ⟨s,t⟩ := h i (by simp)
    have k := ih (fun j q => h j (by simp [q]))
    simp only [List.map_cons,List.sum_cons]
    exact add _ _ _ _ _ _ _ _ (scale _ _ _ _ _ s t) k

theorem readout (a b c n N : ℝ) (h : Cone a b c n) (hn : 0 ≤ N)
    (hN : 4*N^2=(a+b)*(a-b)-c^2) : n ≤ N :=
  Product.scalar N n hn (by linarith only [h.2,hN])

theorem commonCost (R g h G n m C : ℝ) (hr : 0 < R) (nn : 0 ≤ n) (mm : 0 ≤ m)
    (cap : g*h ≤ G) (eq : 4*R*C^2=4*R+(1-G)*(R-1)^2)
    (law : 4*R+(1-g*h)*(R-1)^2 ≤ R*(n+m)^2) : 2*C ≤ n+m := by
  apply Product.scalar _ _ (by positivity)
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_nonneg (sub_nonneg.mpr cap) (sq_nonneg (R-1)),eq,law]

theorem floor (x y z p q e f d v n : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (X : z^2=x*y) (P : 1 ≤ p*x-e^2) (Q : 1 ≤ q*y-f^2)
    (D : d=(p+y)*(q+x)-(e+f)^2) (V : 2*v=p+q+x+y)
    (h : 0 ≤ n) (eN : d=4*n^2) : 1 ≤ n := by
  have u := (Product.squeeze x y z p q e f d v hx hy hz X P Q D V).1
  rw [eN] at u
  apply Product.scalar _ _ h
  apply le_of_mul_le_mul_right _ (show 0 < 4*z^2 by positivity)
  linarith only [u,sq_nonneg (e-f),sq_nonneg (e*f-z^2+1)]

end Pooled
