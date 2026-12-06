/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of the eigenvalues of complex matrices

For a square complex matrix `A`, we show that the eigenvalues of `B` depend continuously on `B`
near `A`, in the following senses:

* `Matrix.eventually_forall_hasEigenvalue_mem`: the spectrum is upper semicontinuous. If `U` is a
  neighborhood of every eigenvalue of `A`, then every `B` near `A` has all its eigenvalues in `U`.
  The proof uses Gershgorin's circle theorem and compactness.
* `Matrix.eventually_nodup_roots_charpoly`: if the eigenvalues of `A` are simple, so are those of
  every `B` near `A`.
* `Matrix.exists_radius_rootMultiplicity_le_card_filter`: around an eigenvalue of `A` of algebraic
  multiplicity `m`, every `B` near `A` has at least `m` eigenvalues counted with multiplicity.
* `Matrix.eventually_forall_rootMultiplicity_gt_one_near`: a multiple eigenvalue of a matrix near
  `A` lies near a multiple eigenvalue of `A`.

We also record that a complex matrix has `Fintype.card n` eigenvalues counted with multiplicity
(`Matrix.card_roots_charpoly`) and the factorization of its characteristic polynomial
(`Matrix.eval_charpoly_eq_prod_roots`).
-/

public section

open Set Filter Topology Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `c` is an eigenvalue of `B` if and only if `B - c • 1` is singular. -/
theorem hasEigenvalue_mulVecLin_iff_det_sub_smul_one {K : Type*} [Field K] {B : Matrix n n K}
    {c : K} :
    Module.End.HasEigenvalue B.mulVecLin c ↔ (B - c • 1).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨v, hvmem, hv0⟩ := h.exists_hasEigenvector
    refine ⟨v, hv0, ?_⟩
    have hv : B *ᵥ v = c • v := by
      rw [← Matrix.mulVecLin_apply]; exact Module.End.mem_eigenspace_iff.mp hvmem
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  · rintro ⟨v, hv0, hv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv

omit [DecidableEq n] in
/-- Upper semicontinuity of the spectrum: if `U` is a neighborhood of every eigenvalue of `A`, then
every matrix near `A` has all its eigenvalues in `U`. -/
theorem eventually_forall_hasEigenvalue_mem {A : Matrix n n ℂ} {U : Set ℂ}
    (hU : ∀ c, Module.End.HasEigenvalue A.mulVecLin c → U ∈ 𝓝 c) :
    ∀ᶠ B in 𝓝 A, ∀ c, Module.End.HasEigenvalue B.mulVecLin c → c ∈ U := by
  classical
  set R : ℝ := ∑ k, ∑ j, ‖A k j‖ + 1
  have hsum : Continuous fun B : Matrix n n ℂ ↦ ∑ k, ∑ j, ‖B k j‖ :=
    continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp (continuous_apply k)).norm
  have h1 : ∀ᶠ B in 𝓝 A, ∑ k, ∑ j, ‖B k j‖ < R :=
    hsum.continuousAt.eventually (gt_mem_nhds (by simp [R]))
  set K := Metric.closedBall (0 : ℂ) R \ interior U
  have hK : IsCompact K := (isCompact_closedBall 0 R).diff isOpen_interior
  have hdet : Continuous fun z : Matrix n n ℂ × ℂ ↦ (z.1 - z.2 • 1).det :=
    (continuous_fst.sub (continuous_snd.smul continuous_const)).matrix_det
  have h2 : ∀ᶠ B in 𝓝 A, ∀ c ∈ K, (B - c • 1).det ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually fun c hc ↦ ?_
    refine hdet.continuousAt.eventually_ne ?_
    intro h0
    exact hc.2 <| mem_interior_iff_mem_nhds.2 <|
      hU c (hasEigenvalue_mulVecLin_iff_det_sub_smul_one.2 h0)
  filter_upwards [h1, h2] with B hB1 hB2 c hc
  by_contra hcU
  refine hB2 c ⟨?_, fun h ↦ hcU (interior_subset h)⟩
    (hasEigenvalue_mulVecLin_iff_det_sub_smul_one.1 hc)
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hc
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrow : ‖B k k‖ + ∑ j ∈ Finset.univ.erase k, ‖B k j‖ ≤ ∑ k, ∑ j, ‖B k j‖ := by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ ‖B k j‖) (Finset.mem_univ k)]
    exact Finset.single_le_sum (f := fun k ↦ ∑ j, ‖B k j‖)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)
  calc ‖c‖ ≤ ‖c - B k k‖ + ‖B k k‖ := norm_le_norm_sub_add c (B k k)
    _ ≤ R := by linarith

/-- A complex square matrix indexed by `n` has `Fintype.card n` eigenvalues counted with
multiplicity. -/
theorem card_roots_charpoly (B : Matrix n n ℂ) :
    Multiset.card B.charpoly.roots = Fintype.card n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

/-- The characteristic polynomial of a complex matrix, evaluated at `c`, is the product of
`c - r` over its eigenvalues `r` counted with multiplicity. -/
theorem eval_charpoly_eq_prod_roots (B : Matrix n n ℂ) (c : ℂ) :
    B.charpoly.eval c = (B.charpoly.roots.map fun r ↦ c - r).prod := by
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq B.charpoly_monic
    (by rw [card_roots_charpoly, Matrix.charpoly_natDegree_eq_dim])]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r _ ↦ ?_
  simp

/-- The roots of the characteristic polynomial are the eigenvalues. -/
theorem mem_roots_charpoly_iff {B : Matrix n n ℂ} {c : ℂ} :
    c ∈ B.charpoly.roots ↔ Module.End.HasEigenvalue B.mulVecLin c := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin,
    mem_roots B.charpoly_monic.ne_zero]

private theorem pow_card_le_prod_of_le {s : Multiset ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ s, a ≤ x) :
    a ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm]
    have hx := h x (Multiset.mem_cons_self x s)
    have ih' := ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)
    exact mul_le_mul hx ih' (pow_nonneg ha _) (ha.trans hx)

/-- Simple eigenvalues stay simple: if `A` has `Fintype.card n` distinct eigenvalues, so does
every matrix near `A`. -/
theorem eventually_nodup_roots_charpoly {A : Matrix n n ℂ}
    (h : A.charpoly.roots.Nodup) : ∀ᶠ B in 𝓝 A, B.charpoly.roots.Nodup := by
  set d := Fintype.card n with hd
  set S := A.charpoly.roots.toFinset
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → δ ≤ dist c c' := by
    by_cases hne : S.offDiag.Nonempty
    · obtain ⟨x, hx, hmin⟩ := S.offDiag.exists_min_image (fun x ↦ dist x.1 x.2) hne
      rw [Finset.mem_offDiag] at hx
      exact ⟨dist x.1 x.2, dist_pos.2 hx.2.2, fun c hc c' hc' hcc ↦
        hmin (c, c') (Finset.mem_offDiag.2 ⟨hc, hc', hcc⟩)⟩
    · exact ⟨1, one_pos, fun c hc c' hc' hcc ↦
        absurd ⟨(c, c'), Finset.mem_offDiag.2 ⟨hc, hc', hcc⟩⟩ hne⟩
  set ε := δ / 3
  have hε : 0 < ε := by positivity
  have hεδ : δ = 3 * ε := by simp only [ε]; ring
  have h1 : ∀ᶠ B in 𝓝 A, ∀ c, Module.End.HasEigenvalue B.mulVecLin c →
      c ∈ ⋃ c₀ ∈ S, Metric.ball c₀ ε := by
    refine eventually_forall_hasEigenvalue_mem fun c hc ↦ ?_
    have hcS : c ∈ S := Multiset.mem_toFinset.2 (mem_roots_charpoly_iff.2 hc)
    exact mem_of_superset (Metric.ball_mem_nhds c hε)
      (Set.subset_biUnion_of_mem (u := fun c₀ ↦ Metric.ball c₀ ε) hcS)
  have h2 : ∀ᶠ B in 𝓝 A, ∀ c₀ ∈ S, ‖B.charpoly.eval c₀‖ < ε ^ d := by
    refine (Filter.eventually_all_finset S).2 fun c₀ hc₀ ↦ ?_
    have hcont : Continuous fun B : Matrix n n ℂ ↦
        ‖(Matrix.scalar n c₀ - B).det‖ :=
      (continuous_const.sub continuous_id).matrix_det.norm
    have h0 : ‖(Matrix.scalar n c₀ - A).det‖ = 0 := by
      rw [← Matrix.eval_charpoly, (mem_roots A.charpoly_monic.ne_zero).1
        (Multiset.mem_toFinset.1 hc₀), norm_zero]
    have := (hcont.tendsto A).eventually (gt_mem_nhds (a := ε ^ d)
      (by change ‖(Matrix.scalar n c₀ - A).det‖ < ε ^ d; rw [h0]; exact pow_pos hε d))
    filter_upwards [this] with B hB
    rwa [Matrix.eval_charpoly]
  filter_upwards [h1, h2] with B hB1 hB2
  have hex : ∀ c₀ ∈ S, ∃ r, r ∈ B.charpoly.roots.toFinset ∧ dist r c₀ < ε := by
    intro c₀ hc₀
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hfar : ∀ r ∈ B.charpoly.roots, ε ≤ ‖c₀ - r‖ := by
      intro r hr
      have hr' := hB1 r (mem_roots_charpoly_iff.1 hr)
      rw [Set.mem_iUnion₂] at hr'
      obtain ⟨c₁, hc₁, hrc₁⟩ := hr'
      rw [Metric.mem_ball] at hrc₁
      rw [← dist_eq_norm, dist_comm]
      by_cases hcc : c₁ = c₀
      · subst hcc
        exact hno r (Multiset.mem_toFinset.2 hr)
      · have := hδS c₁ hc₁ c₀ hc₀ hcc
        have := dist_triangle c₁ r c₀
        rw [dist_comm] at hrc₁
        linarith
    have hprod := pow_card_le_prod_of_le hε.le (s := B.charpoly.roots.map fun r ↦ ‖c₀ - r‖)
      (fun x hx ↦ by obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx; exact hfar r hr)
    rw [Multiset.card_map, card_roots_charpoly, ← Multiset.norm_prod_map,
      ← eval_charpoly_eq_prod_roots] at hprod
    exact (hB2 c₀ hc₀).not_ge hprod
  choose! f hf using hex
  have hcardS : S.card = d := by
    rw [Multiset.toFinset_card_of_nodup h, card_roots_charpoly]
  have hle : S.card ≤ B.charpoly.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn f (fun c hc ↦ (hf c hc).1) fun c hc c' hc' hff ↦ ?_
    by_contra hcc
    have := hδS c hc c' hc' hcc
    have h1 := (hf c hc).2
    have h2 := (hf c' hc').2
    rw [hff] at h1
    have := dist_triangle c (f c') c'
    rw [dist_comm] at h1
    linarith
  rw [← Multiset.toFinset_card_eq_card_iff_nodup]
  exact le_antisymm (Multiset.toFinset_card_le _) (by rw [card_roots_charpoly]; omega)

private theorem prod_le_pow_card_of_le {s : Multiset ℝ} {a : ℝ} (h0 : ∀ x ∈ s, 0 ≤ x)
    (h : ∀ x ∈ s, x ≤ a) : s.prod ≤ a ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm]
    have hx := h x (Multiset.mem_cons_self x s)
    have hx0 := h0 x (Multiset.mem_cons_self x s)
    have ih' := ih (fun y hy ↦ h0 y (Multiset.mem_cons_of_mem hy))
      (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))
    exact mul_le_mul ih' hx hx0 (pow_nonneg (hx0.trans hx) _)

private theorem prod_map_filter_mul {s : Multiset ℂ} (f : ℂ → ℝ) (P : ℂ → Prop)
    [DecidablePred P] :
    (s.map f).prod = ((s.filter P).map f).prod * ((s.filter fun x ↦ ¬P x).map f).prod := by
  conv_lhs => rw [← Multiset.filter_add_not P s]
  rw [Multiset.map_add, Multiset.prod_add]

/-- Norm form of `Matrix.eval_charpoly_eq_prod_roots`. -/
theorem norm_eval_charpoly_eq_prod_roots (B : Matrix n n ℂ) (z : ℂ) :
    ‖B.charpoly.eval z‖ = (B.charpoly.roots.map fun r ↦ ‖z - r‖).prod := by
  rw [eval_charpoly_eq_prod_roots, Multiset.norm_prod_map]

/-- Eigenvalues do not lose multiplicity under perturbation: around each eigenvalue `c` of `A`
of multiplicity `m`, every matrix near `A` has at least `m` eigenvalues (with multiplicity), and
all its eigenvalues lie near those of `A`. -/
theorem exists_radius_rootMultiplicity_le_card_filter (A : Matrix n n ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, r ≤ ρ ∧
      (∀ c ∈ A.charpoly.roots, ∀ c' ∈ A.charpoly.roots, c ≠ c' → 2 * r ≤ dist c c') ∧
      ∀ᶠ B in 𝓝 A, (∀ x ∈ B.charpoly.roots, ∃ c ∈ A.charpoly.roots, dist x c < r) ∧
        ∀ c ∈ A.charpoly.roots, A.charpoly.rootMultiplicity c ≤
          Multiset.card (B.charpoly.roots.filter fun x ↦ dist x c < r) := by
  set d := Fintype.card n with hd
  classical
  set S := A.charpoly.roots.toFinset
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → δ ≤ dist c c' := by
    by_cases hne : S.offDiag.Nonempty
    · obtain ⟨x, hx, hmin⟩ := S.offDiag.exists_min_image (fun x ↦ dist x.1 x.2) hne
      rw [Finset.mem_offDiag] at hx
      exact ⟨dist x.1 x.2, dist_pos.2 hx.2.2, fun c hc c' hc' hcc ↦
        hmin (c, c') (Finset.mem_offDiag.2 ⟨hc, hc', hcc⟩)⟩
    · exact ⟨1, one_pos, fun c hc c' hc' hcc ↦
        absurd ⟨(c, c'), Finset.mem_offDiag.2 ⟨hc, hc', hcc⟩⟩ hne⟩
  set R : ℝ := ∑ c ∈ S, ‖c‖
  have hR : ∀ c ∈ S, ‖c‖ ≤ R := fun c hc ↦
    Finset.single_le_sum (f := fun c ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) hc
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set L : ℝ := 2 * R + 2
  have hL1 : 1 ≤ L := by simp only [L]; linarith
  set e₁ : ℝ := min (δ / 3) 1
  have he₁ : 0 < e₁ := lt_min (by positivity) one_pos
  have he₁1 : e₁ ≤ 1 := min_le_right _ _
  set ρ₀ : ℝ := min (min 1 (δ / 3)) (min (e₁ ^ d / (2 ^ (d + 1) * L ^ d)) (2 * ρ))
  have hρ₀ : 0 < ρ₀ := by
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hρ₀1 : ρ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀δ : ρ₀ ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀e : ρ₀ ≤ e₁ ^ d / (2 ^ (d + 1) * L ^ d) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀ρ : ρ₀ ≤ 2 * ρ := (min_le_right _ _).trans (min_le_right _ _)
  set r := ρ₀ / 2
  have hr : 0 < r := by positivity
  refine ⟨r, hr, by simp only [r]; linarith, fun c hc c' hc' hcc ↦ ?_, ?_⟩
  · have := hδS c (Multiset.mem_toFinset.2 hc) c' (Multiset.mem_toFinset.2 hc') hcc
    simp only [r]; linarith
  -- localization of the roots of `B`
  have h1 : ∀ᶠ B in 𝓝 A, ∀ x ∈ B.charpoly.roots, ∃ c ∈ A.charpoly.roots, dist x c < r := by
    have := eventually_forall_hasEigenvalue_mem (A := A) (U := ⋃ c ∈ S, Metric.ball c r)
      fun c hc ↦ by
      have hcS : c ∈ S := Multiset.mem_toFinset.2 (mem_roots_charpoly_iff.2 hc)
      exact mem_of_superset (Metric.ball_mem_nhds c hr)
        (Set.subset_biUnion_of_mem (u := fun c₀ ↦ Metric.ball c₀ r) hcS)
    filter_upwards [this] with B hB x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hB x (mem_roots_charpoly_iff.1 hx))
    exact ⟨c, Multiset.mem_toFinset.1 hc, hxc⟩
  -- closeness of the characteristic polynomials at the evaluation points
  set η : ℝ := (ρ₀ / 2) ^ d * e₁ ^ d / 2
  have hη : 0 < η := by positivity
  have h2 : ∀ᶠ B in 𝓝 A, ∀ c ∈ S,
      ‖B.charpoly.eval (c + ρ₀) - A.charpoly.eval (c + ρ₀)‖ < η := by
    refine (Filter.eventually_all_finset S).2 fun c _ ↦ ?_
    have hcont : Continuous fun B : Matrix n n ℂ ↦
        ‖(Matrix.scalar n (c + ρ₀) - B).det -
          (Matrix.scalar n (c + ρ₀) - A).det‖ :=
      ((continuous_const.sub continuous_id).matrix_det.sub continuous_const).norm
    have := (hcont.tendsto A).eventually (gt_mem_nhds (a := η) (by simpa using hη))
    filter_upwards [this] with B hB
    rwa [Matrix.eval_charpoly, Matrix.eval_charpoly]
  filter_upwards [h1, h2] with B hB1 hB2
  refine ⟨hB1, fun c₀ hc₀ ↦ ?_⟩
  have hc₀S : c₀ ∈ S := Multiset.mem_toFinset.2 hc₀
  set z : ℂ := c₀ + ρ₀
  set m := A.charpoly.rootMultiplicity c₀
  set k := Multiset.card (B.charpoly.roots.filter fun x ↦ dist x c₀ < r)
  by_contra hlt
  push Not at hlt
  have hkm : k ≤ m - 1 := by omega
  have hzc₀ : ‖z - c₀‖ = ρ₀ := by
    simp only [z, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hρ₀.le]
  -- upper bound for `|p(z)|`
  have hp : ‖A.charpoly.eval z‖ ≤ ρ₀ ^ m * L ^ d := by
    rw [norm_eval_charpoly_eq_prod_roots, prod_map_filter_mul _ (fun x ↦ x = c₀)]
    have hfil : A.charpoly.roots.filter (fun x ↦ x = c₀) = Multiset.replicate m c₀ := by
      rw [Multiset.filter_eq', count_roots]
    rw [hfil, Multiset.map_replicate, Multiset.prod_replicate, hzc₀]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (prod_le_pow_card_of_le (a := L) (fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg _) ?_).trans ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
      have hcS : c ∈ S := Multiset.mem_toFinset.2 (Multiset.mem_of_mem_filter hc)
      have := hR c hcS
      have := hR c₀ hc₀S
      calc ‖z - c‖ ≤ ‖z‖ + ‖c‖ := norm_sub_le _ _
        _ ≤ (‖c₀‖ + ρ₀) + ‖c‖ := by
          gcongr
          simpa [z, Complex.norm_real, Real.norm_of_nonneg hρ₀.le] using norm_add_le c₀ (ρ₀ : ℂ)
        _ ≤ L := by simp only [L]; linarith
    · rw [Multiset.card_map]
      refine pow_le_pow_right₀ hL1 ?_
      calc _ ≤ Multiset.card A.charpoly.roots := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = d := card_roots_charpoly A
  -- lower bound for `|q(z)|`
  have hq : (ρ₀ / 2) ^ (m - 1) * e₁ ^ d ≤ ‖B.charpoly.eval z‖ := by
    rw [norm_eval_charpoly_eq_prod_roots, prod_map_filter_mul _ (fun x ↦ dist x c₀ < r)]
    have hnear := pow_card_le_prod_of_le (a := ρ₀ / 2) (by positivity)
      (s := (B.charpoly.roots.filter fun x ↦ dist x c₀ < r).map fun x ↦ ‖z - x‖) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        have hxc := (Multiset.mem_filter.1 hx).2
        rw [dist_eq_norm] at hxc
        have := norm_sub_norm_le (z - c₀) (x - c₀)
        rw [hzc₀, show z - c₀ - (x - c₀) = z - x by ring] at this
        simp only [r] at hxc
        linarith)
    have hfar := pow_card_le_prod_of_le (a := e₁) he₁.le
      (s := (B.charpoly.roots.filter fun x ↦ ¬dist x c₀ < r).map fun x ↦ ‖z - x‖) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        obtain ⟨hxr, hxc⟩ := Multiset.mem_filter.1 hx
        obtain ⟨c₁, hc₁, hxc₁⟩ := hB1 x hxr
        have hne : c₁ ≠ c₀ := by rintro rfl; exact hxc hxc₁
        have hsep := hδS c₁ (Multiset.mem_toFinset.2 hc₁) c₀ hc₀S hne
        have h3 := dist_triangle c₁ x c₀
        have h4 := dist_triangle x z c₀
        rw [dist_comm] at hxc₁
        have h5 : dist z c₀ = ρ₀ := by rw [dist_eq_norm, hzc₀]
        have h6 : dist z x = ‖z - x‖ := dist_eq_norm z x
        rw [dist_comm x z] at h4
        have : δ / 3 ≤ ‖z - x‖ := by simp only [r] at hxc₁; linarith
        exact (min_le_left _ _).trans this)
    rw [Multiset.card_map] at hnear hfar
    have hkd : Multiset.card (B.charpoly.roots.filter fun x ↦ ¬dist x c₀ < r) ≤ d := by
      calc _ ≤ Multiset.card B.charpoly.roots := Multiset.card_le_card (Multiset.filter_le _ _)
        _ = d := card_roots_charpoly B
    have hρ2 : ρ₀ / 2 ≤ 1 := by linarith
    calc (ρ₀ / 2) ^ (m - 1) * e₁ ^ d ≤ (ρ₀ / 2) ^ k * e₁ ^ Multiset.card
          (B.charpoly.roots.filter fun x ↦ ¬dist x c₀ < r) :=
          mul_le_mul (pow_le_pow_of_le_one (by positivity) hρ2 hkm)
            (pow_le_pow_of_le_one he₁.le he₁1 hkd) (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul hnear hfar (by positivity)
          (Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg _)
  -- contradiction
  have hdiff := hB2 c₀ hc₀S
  have htri := norm_sub_norm_le (B.charpoly.eval z) (A.charpoly.eval z)
  have hm1 : 1 ≤ m := by
    have : 0 < Multiset.count c₀ A.charpoly.roots := Multiset.count_pos.2 hc₀
    rw [count_roots] at this; omega
  have hmd : m ≤ d := by
    have := Multiset.count_le_card c₀ A.charpoly.roots
    rwa [count_roots, card_roots_charpoly] at this
  have hρ2 : ρ₀ / 2 ≤ 1 := by linarith
  have hsplit : ρ₀ ^ m * L ^ d ≤ (ρ₀ / 2) ^ (m - 1) * (e₁ ^ d / 2) := by
    have e1 : ρ₀ ^ m = (ρ₀ / 2) ^ (m - 1) * (ρ₀ * 2 ^ (m - 1)) := by
      have hm' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm', pow_succ]
      rw [div_pow]
      field_simp
    have e2 : (2 : ℝ) ^ (m - 1) ≤ 2 ^ d := pow_le_pow_right₀ one_le_two (by omega)
    have e3 : ρ₀ * 2 ^ d * L ^ d ≤ e₁ ^ d / 2 := by
      rw [le_div_iff₀ (by positivity), pow_succ] at hρ₀e
      nlinarith
    rw [e1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ρ₀ * 2 ^ (m - 1) * L ^ d ≤ ρ₀ * 2 ^ d * L ^ d := by gcongr
      _ ≤ _ := e3
  have hηle : η ≤ (ρ₀ / 2) ^ (m - 1) * (e₁ ^ d / 2) := by
    simp only [η]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hρ2 (by omega))
      (by positivity)
  have hhalf : (ρ₀ / 2) ^ (m - 1) * (e₁ ^ d / 2) = (ρ₀ / 2) ^ (m - 1) * e₁ ^ d / 2 := by ring
  have hpos : 0 < (ρ₀ / 2) ^ (m - 1) * e₁ ^ d := by positivity
  linarith

private theorem sum_card_filter_dist_le (s : Multiset ℂ) {S : Finset ℂ} {r : ℝ}
    (hdisj : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r ≤ dist c c') :
    ∑ c ∈ S, Multiset.card (s.filter fun x ↦ dist x c < r) ≤ Multiset.card s := by
  classical
  simp only [← Multiset.countP_eq_card_filter]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.countP_cons, Finset.sum_add_distrib, Multiset.card_cons]
    have h1 : ∑ c ∈ S, (if dist x c < r then 1 else 0) ≤ 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      have := hdisj a ha.1 b hb.1 hab
      have := dist_triangle a x b
      rw [dist_comm a x] at this
      linarith [ha.2, hb.2]
    omega

/-- A multiple eigenvalue of a matrix near `A` lies near a multiple eigenvalue of `A`. -/
theorem eventually_forall_rootMultiplicity_gt_one_near (A : Matrix n n ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ B in 𝓝 A, ∀ c', 1 < B.charpoly.rootMultiplicity c' →
      ∃ c, 1 < A.charpoly.rootMultiplicity c ∧ dist c' c < ρ := by
  set d := Fintype.card n with hd
  classical
  obtain ⟨r, hr, hrρ, hdisj, hev⟩ := exists_radius_rootMultiplicity_le_card_filter A hρ
  filter_upwards [hev] with B ⟨hloc, hcount⟩ c' hc'
  have hc'r : c' ∈ B.charpoly.roots := by
    rw [← Multiset.count_pos, count_roots]; omega
  obtain ⟨c₀, hc₀, hdist⟩ := hloc c' hc'r
  refine ⟨c₀, ?_, hdist.trans_le hrρ⟩
  by_contra hle
  push Not at hle
  set S := A.charpoly.roots.toFinset
  have hsum : ∑ c ∈ S, A.charpoly.rootMultiplicity c = d := by
    simp only [← count_roots]
    rw [Multiset.toFinset_sum_count_eq, card_roots_charpoly]
  have hlt : ∑ c ∈ S, A.charpoly.rootMultiplicity c <
      ∑ c ∈ S, Multiset.card (B.charpoly.roots.filter fun x ↦ dist x c < r) := by
    refine Finset.sum_lt_sum (fun c hc ↦ hcount c (Multiset.mem_toFinset.1 hc))
      ⟨c₀, Multiset.mem_toFinset.2 hc₀, ?_⟩
    have h2 : 2 ≤ Multiset.count c' (B.charpoly.roots.filter fun x ↦ dist x c₀ < r) := by
      rw [Multiset.count_filter_of_pos (p := fun x ↦ dist x c₀ < r) hdist, count_roots]; omega
    have := Multiset.count_le_card c' (B.charpoly.roots.filter fun x ↦ dist x c₀ < r)
    omega
  have hle' := sum_card_filter_dist_le B.charpoly.roots (S := S) (r := r)
    fun c hc c' hc' hcc ↦ hdisj c (Multiset.mem_toFinset.1 hc) c' (Multiset.mem_toFinset.1 hc') hcc
  rw [card_roots_charpoly] at hle'
  omega

end Matrix
