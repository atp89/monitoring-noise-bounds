module
public import Solution.Assembly
public import Solution.Meter
public import Solution.Model

@[expose] public section

namespace NoiseBounds
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem sampleCap {x y e f V z E : ℝ} (eq : z^2=x*y) (h : Sample x y e f V E) :
    Assembly.AtCap z e f V E := by
  obtain ⟨hx,hy,p,q,l,r,t,d⟩ := h
  exact ⟨x,y,p,q,_,hx,hy,eq,l,r,rfl,t,d⟩

theorem equalSample (z r E : ℝ) (hz : 0 < z)
    (lo : -E*z ≤ Frontier.F r z) (hi : Frontier.F r z ≤ E*z) :
    Sample z z r r (2*z+Frontier.F r z/z) E :=
  ⟨hz,hz,Assembly.equalInput z r E hz lo hi⟩

theorem windowWitness (Z s U E : ℝ) (b : Bool) (W : ℝ) (hz : 0 < Z)
    (g : b=true → U*U ≤ Z*Z)
    (caps : ∀ k : ℝ, 1 ≤ k → k ≤ 4 →
       -E*(k*Z) ≤ Frontier.F (k*U-s) (k*Z) ∧ Frontier.F (k*U-s) (k*Z) ≤ E*(k*Z))
    (endpt : 2*(4*Z)+Frontier.F (4*U-s) (4*Z)/(4*Z)=W) :
    Feasible Window b E W := by
  refine ⟨Z,Z,-s,-s,U,U,g,?_,?_⟩
  · intro k hk
    have kp : 0 < k := lt_of_lt_of_le zero_lt_one hk.1
    obtain ⟨l,r⟩ := caps k hk.1 hk.2
    rw [show -s+k*U=k*U-s by ring]
    exact ⟨_,equalSample _ _ _ (by positivity) (by linarith only [l]) r⟩
  · obtain ⟨l,r⟩ := caps 4 (by norm_num) le_rfl
    rw [show -s+4*U=4*U-s by ring,← endpt]
    exact equalSample _ _ _ (by positivity) (by linarith only [l]) r

theorem limited (E W : ℝ) (he : 0 < E) (es : E ≤ 1/5) (m : Feasible Two true E W) :
    3/E+13*E/12 ≤ W := by
  obtain ⟨x,y,a,b,u,v,g,s,t⟩ := m
  obtain ⟨V,l⟩ := s 1 (Or.inl rfl)
  simp only [one_mul] at l
  have pos := mul_pos l.1 l.2.1
  have sq := Real.sq_sqrt pos.le
  exact Assembly.endpointBound E (Real.sqrt (x*y)) a b u v V W he es
    (Real.sqrt_pos.2 pos) (by rw [sq]; exact g rfl) (sampleCap sq l)
    (sampleCap (by rw [mul_pow,sq];ring) t)

theorem limitedAttainment (E : ℝ) (he : 0 < E) :
    Feasible Window true E (3/E+13*E/12) := by
  let z := (3/8*(1+25*E^2/36))/E
  have hz : 0 < z := by dsimp [z]; positivity
  have eq : E*z=3/8*(1+25*E^2/36) := by dsimp [z]; field_simp
  apply windowWitness z (5*E/6) z E true _ hz (fun _ => le_rfl)
  · intro k a b
    have h := Restricted.witness E z k he hz eq a b
    exact ⟨h.1,h.2.1⟩
  · have h := Restricted.witness E z 4 he hz eq (by norm_num) le_rfl
    rw [h.2.2.1,mul_div_cancel_right₀ _ (show (4:ℝ)*z ≠ 0 by positivity)]
    linarith only [h.2.2.2]

end NoiseBounds
