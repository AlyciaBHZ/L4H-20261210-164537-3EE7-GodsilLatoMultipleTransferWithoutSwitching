import Dynamics

namespace ThreeTransfer
noncomputable section
open scoped Matrix.Norms.Operator
open Real NormedSpace

def core : Finset I := {0,1,2}

lemma distinct_score {a b : I} (ha : a ∈ core) (hb : b ∈ core) (hne : a ≠ b) :
    score a ≠ score b := by
  simp only [core, Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> subst a <;> subst b <;>
    norm_num [score0,score1,score2] at *

lemma data {a b : I} (ha : a ∈ core) (hb : b ∈ core) (hne : a ≠ b) :
    J b a = 1 ∧ U b a = -1 ∧ V b a = -2 ∧
    ((B b a = -3 ∧ D b a = 12) ∨ (B b a = 3 ∧ D b a = -12)) := by
  simp only [core, Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> subst a <;> subst b <;>
    first | exact (hne rfl).elim | decide +kernel

lemma projection {a : I} (ha : a ∈ core) (M : Mat 11) (b : I) :
    (M * liftZ P) b a = M b a := by
  have col : ∀ i : I, P i a = if i = a then 1 else 0 := by
    simp only [core, Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with ha|ha|ha <;> subst a <;> intro i <;> fin_cases i <;> decide +kernel
  rw [Matrix.mul_apply]
  simp [liftZ,col]

lemma transfer_at {a b : I} (ha : a ∈ core) (t e : ℝ)
    (hc : Real.cos (t*√3) = -(1/2)) (hs : Real.sin (t*√3) = e * √3 / 2)
    (hj : J b a = 1) (hu : U b a = -1) (hv : V b a = -2)
    (hb : e * (B b a : ℝ) = 3) (hd : e * (D b a : ℝ) = -12) :
    GodsilLato.HasPST (liftZ A) a b := by
  have hh := congrArg (fun M : Mat 11 => M b a) (equation t)
  have sq : (√3:ℝ) ≠ 0 := by positivity
  have hc' : Real.cos (t * (2 * √3)) = -(1/2) := by
    rw [show t * (2 * √3) = 2*(t*√3) by ring,Real.cos_two_mul,hc]
    norm_num
  have hs' : Real.sin (t * (2 * √3)) / (2*√3) = -e/4 := by
    rw [show t * (2 * √3) = 2*(t*√3) by ring,Real.sin_two_mul,hs,hc]
    field_simp
    ring
  have hs1 : Real.sin (t*√3) / √3 = e/2 := by rw [hs]; field_simp
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,projection ha,hc,hc',hs',hs1] at hh
  simp only [liftZ,Matrix.map_apply,hj,hu,hv,Int.cast_one,Int.cast_neg,Int.cast_ofNat] at hh
  refine ⟨t,?_⟩
  have he : (exp (t • liftZ A)) b a = 1 := by
    unfold liftZ
    linarith only [hh,hb,hd]
  rw [he,norm_one]

theorem transfer {a b : I} (ha : a ∈ core) (hb : b ∈ core) (hne : a ≠ b) :
    GodsilLato.HasPST (liftZ A) a b := by
  let θ := Real.pi - Real.pi/3
  have hcos : Real.cos θ = -(1/2) := by unfold θ; rw [Real.cos_pi_sub,Real.cos_pi_div_three]
  have hsin : Real.sin θ = √3 / 2 := by unfold θ; rw [Real.sin_pi_sub,Real.sin_pi_div_three]
  have hsq : (√3:ℝ) ≠ 0 := by positivity
  obtain ⟨j,u,v,h⟩ := data ha hb hne
  rcases h with ⟨m,n⟩|⟨m,n⟩
  · apply transfer_at ha (-θ / √3) (-1) _ _ j u v
    all_goals norm_num [m,n,div_mul_cancel₀ _ hsq,hcos,hsin,neg_div]
  · apply transfer_at ha (θ / √3) 1 _ _ j u v
    all_goals norm_num [m,n,div_mul_cancel₀ _ hsq,hcos,hsin]
end
end ThreeTransfer
