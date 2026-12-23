import Mathlib

open scoped Matrix.Norms.Operator
open NormedSpace
namespace ThreeTransfer
noncomputable section
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma evolve (A : Mat n) (F : ℝ → Mat n)
    (hf : ∀ t, HasDerivAt F (A * F t) t) (t : ℝ) :
    exp (t • A) * F 0 = F t := by
  let G := fun x : ℝ => exp ((t-x) • A) * F x
  have hg : ∀ x : ℝ, HasDerivAt G 0 x := by
    intro x
    have h := (hasDerivAt_exp_smul_const A (t-x)).scomp x ((hasDerivAt_id' x).const_sub t)
    have h' := h.mul (hf x)
    apply h'.congr_deriv
    simp [mul_assoc]
  have h := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv) 0 t
  simpa [G] using h

lemma steady (A J : Mat n) (h : A * J = 0) (t : ℝ) :
    exp (t • A) * J = J := by
  apply evolve A (fun _ => J)
  intro x
  rw [h]
  exact hasDerivAt_const x J

lemma rotate (A U B : Mat n) (r : ℝ) (hr : r ≠ 0)
    (hu : A * U = B) (hb : A * B = (-(r^2)) • U) (t : ℝ) :
    exp (t • A) * U = Real.cos (t*r) • U + (Real.sin (t*r) / r) • B := by
  let F := fun x : ℝ => Real.cos (x*r) • U + (Real.sin (x*r) / r) • B
  have hf : ∀ x, HasDerivAt F (A * F x) x := by
    intro x
    have h := (hasDerivAt_id' x).mul_const r
    apply ((h.cos.smul_const U).add ((h.sin.div_const r).smul_const B)).congr_deriv
    simp only [F,mul_add,mul_smul_comm,hu,hb,smul_smul,one_mul]
    rw [add_comm]
    congr 1
    · field_simp
    · congr 1
      field_simp
  simpa [F] using evolve A F hf t
end
end ThreeTransfer
