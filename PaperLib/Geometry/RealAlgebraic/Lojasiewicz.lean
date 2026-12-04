/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Geometry.RealAlgebraic.Dimension

/-!
# Semialgebraic Łojasiewicz Comparison and Basic Closed Distance Inequalities

On $\mathbb{R}^n$ (`Fin n → ℝ`), any two continuous semialgebraic functions $f, g : K \to
\mathbb{R}$ on a compact semialgebraic domain $K$ satisfying $f(x) = 0 \implies g(x) = 0$ obey a
uniform Łojasiewicz comparison inequality $|g(x)|^N \le c |f(x)|$ with $c > 0$ and $N \ge 1$
(`RealAlgebraic.exists_lojasiewicz_of_isSemialgebraic_isCompact`, Bochnak–Coste–Roy
Proposition 2.6.4 / Corollary 2.6.7). Specializing to the Euclidean point-to-set distance
`TauCeti.euclidInfDist S` and the constraint violation sum $\sum_{i=1}^s \max(-g_i(x), 0)$ of a
nonempty basic closed semialgebraic set $S = \{x \in \mathbb{R}^n \mid \forall i,\, g_i(x) \ge 0\}$
yields uniform Łojasiewicz distance bounds (`RealAlgebraic.exists_lojasiewicz_basicClosedSet_sum`,
`RealAlgebraic.exists_lojasiewicz_basicClosedSet`,
`RealAlgebraic.exists_lojasiewicz_basicClosedSet_rpow`).

## Main declarations

- `RealAlgebraic.isDefinable_semialgebraic_iff`,
  `RealAlgebraic.isDefinable_of_isSemialgebraic`,
  `RealAlgebraic.isDefinableFun_semialgebraic_iff`,
  `RealAlgebraic.isDefinableFun_eval_of_isSemialgebraic`,
  `RealAlgebraic.isDefinableFun_unit_of_isSemialgebraicOn`,
  `RealAlgebraic.isDefinableFun_fin_one_of_isSemialgebraicOn`,
  `RealAlgebraic.isDefinableFun_unit_of_isSemialgebraicMap`,
  `RealAlgebraic.isDefinableFun_fin_one_of_isSemialgebraicMap`,
  `RealAlgebraic.isDefinableFun_euclidInfDist`,
  `RealAlgebraic.isDefinableFun_infDist`: bridges between `TauCeti.IsSemialgebraic` /
  `TauCeti.IsSemialgebraicOn` / `TauCeti.IsSemialgebraicMap` and
  `Real.semialgebraicOMinimalStructure`.
- `Real.OMinimalStructure.IsDefinableFun.max`, `Real.OMinimalStructure.IsDefinableFun.min`,
  `Real.OMinimalStructure.IsDefinableFun.sum`, `Real.OMinimalStructure.IsDefinableFun.pow`:
  definable-function lattice, finite-sum, and natural-power calculus.
- `RealAlgebraic.exists_lojasiewicz_of_isSemialgebraic_isCompact`,
  `RealAlgebraic.exists_lojasiewicz_of_isSemialgebraicOn_isCompact`: semialgebraic Łojasiewicz
  comparison inequality on compact semialgebraic domains via polynomial boundedness of
  `Real.semialgebraicOMinimalStructure`.
- `RealAlgebraic.exists_lojasiewicz_euclidInfDist_of_isClosed`,
  `RealAlgebraic.exists_lojasiewicz_basicClosedSet_sum`,
  `RealAlgebraic.exists_lojasiewicz_basicClosedSet`,
  `RealAlgebraic.exists_lojasiewicz_basicClosedSet_rpow`: Łojasiewicz Euclidean distance bounds for
  closed and basic closed semialgebraic sets.
- `RealAlgebraic.lojasiewicz_sq_witness_Icc_fin_one`,
  `RealAlgebraic.lojasiewicz_basicClosedSet_witness_Icc_fin_one`,
  `RealAlgebraic.not_exists_lojasiewicz_univ_fin_two`: positive witnesses on $[-1, 1]$ and $[-2, 2]$
  and global non-compactness sharpness counterexample on $\mathbb{R}^2$.
-/

@[expose] public section

open Filter MvPolynomial Set Topology

/-! ### Lattice, Finite-Sum, and Power Calculus for O-Minimal Definable Functions -/

namespace Real.OMinimalStructure.IsDefinableFun

variable {D : Real.OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}

/-- Pointwise maximum of two definable functions on `U` is definable on `U`. -/
protected theorem max {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ Max.max (f x) (g x)) := by
  have hle : ∀ x ∈ U, Max.max (f x) (g x) = (f x + g x + |f x - g x|) / 2 := fun x _ ↦ by
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  exact (((hf.add hg).add (hf.sub hg).abs).div (const hf.definable_domain 2)
    (fun _ _ ↦ two_ne_zero)).congr fun x hx ↦ (hle x hx).symm

/-- Pointwise minimum of two definable functions on `U` is definable on `U`. -/
protected theorem min {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) (hg : D.IsDefinableFun U g) :
    D.IsDefinableFun U (fun x ↦ Min.min (f x) (g x)) := by
  have hle : ∀ x ∈ U, Min.min (f x) (g x) = (f x + g x - |f x - g x|) / 2 := fun x _ ↦ by
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  exact (((hf.add hg).sub (hf.sub hg).abs).div (const hf.definable_domain 2)
    (fun _ _ ↦ two_ne_zero)).congr fun x hx ↦ (hle x hx).symm

/-- Pointwise finite sum of definable functions on a definable domain `U` is definable on `U`. -/
theorem sum {ι : Type*} (hU : D.IsDefinable U) (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const hU 0
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ (Finset.sum_insert ha (f := fun i ↦ f i x)).symm

/-- Pointwise natural power of a definable function on `U` is definable on `U`. -/
protected theorem pow {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun U f) (k : ℕ) :
    D.IsDefinableFun U (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa using const hf.definable_domain 1
  | succ k ih => exact (ih.mul hf).congr fun x _ ↦ (pow_succ (f x) k).symm

end Real.OMinimalStructure.IsDefinableFun

namespace RealAlgebraic

open TauCeti

/-! ### Definable-Function Bridges for `Real.semialgebraicOMinimalStructure` -/

section DefinableBridges

variable {n : ℕ}

/-- A subset `K ⊆ Fin n → ℝ` is definable in `Real.semialgebraicOMinimalStructure` if and only if
`TauCeti.IsSemialgebraic K`. -/
@[grind =]
theorem isDefinable_semialgebraic_iff {K : Set (Fin n → ℝ)} :
    Real.semialgebraicOMinimalStructure.IsDefinable K ↔ IsSemialgebraic K := by
  rw [Real.OMinimalStructure.isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff]

/-- Every semialgebraic subset `K ⊆ Fin n → ℝ` is definable in
`Real.semialgebraicOMinimalStructure`. -/
theorem isDefinable_of_isSemialgebraic {K : Set (Fin n → ℝ)} (hK : IsSemialgebraic K) :
    Real.semialgebraicOMinimalStructure.IsDefinable K :=
  isDefinable_semialgebraic_iff.mpr hK

/-- Characterization of `Real.semialgebraicOMinimalStructure.IsDefinableFun` via semialgebraicity
of the `(n + 1)`-coordinate graph. -/
theorem isDefinableFun_semialgebraic_iff {K : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K f ↔
      IsSemialgebraic {z : Fin (n + 1) → ℝ | Fin.init z ∈ K ∧ z (Fin.last n) = f (Fin.init z)} := by
  rw [Real.OMinimalStructure.isDefinableFun_iff, isDefinable_semialgebraic_iff]

/-- Every multivariate polynomial `P : MvPolynomial (Fin n) ℝ` defines a definable function on any
semialgebraic domain `K ⊆ Fin n → ℝ`. -/
theorem isDefinableFun_eval_of_isSemialgebraic {K : Set (Fin n → ℝ)} (hK : IsSemialgebraic K)
    (P : MvPolynomial (Fin n) ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (fun x ↦ MvPolynomial.eval x P) :=
  Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial _ (isDefinable_of_isSemialgebraic hK) P

/-- Every scalar `TauCeti.IsSemialgebraicOn` function `(Fin n → ℝ) → (Unit → ℝ)` on `K` is
definable on `K` in `Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_unit_of_isSemialgebraicOn {K : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Unit → ℝ} (hf : IsSemialgebraicOn f K) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (fun x ↦ f x ()) := by
  rw [isDefinableFun_semialgebraic_iff]
  let g : Fin n ⊕ Unit → Fin (n + 1) := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  convert hf.graph.preimage_comp g using 1
  ext z
  rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [mem_ofPred_eq, funext_iff, Function.comp_apply, Unique.forall_iff, g, Sum.elim_inr]
  exact ⟨fun ⟨hK, hz⟩ ↦ ⟨hK, hz.symm⟩, fun ⟨hK, hz⟩ ↦ ⟨hK, hz.symm⟩⟩

/-- Every scalar `TauCeti.IsSemialgebraicOn` function `(Fin n → ℝ) → (Fin 1 → ℝ)` on `K` is
definable on `K` in `Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_fin_one_of_isSemialgebraicOn {K : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin 1 → ℝ} (hf : IsSemialgebraicOn f K) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (fun x ↦ f x 0) := by
  let e : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (),
      left_inv := fun _ ↦ rfl, right_inv := fun i ↦ Subsingleton.elim _ i }
  exact isDefinableFun_unit_of_isSemialgebraicOn ((isSemialgebraicOn_comp_equiv_iff e).mpr hf)

/-- Every global scalar `TauCeti.IsSemialgebraicMap` `(Fin n → ℝ) → (Unit → ℝ)` restricts to a
definable function on any semialgebraic subset `K ⊆ Fin n → ℝ`. -/
theorem isDefinableFun_unit_of_isSemialgebraicMap {K : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Unit → ℝ} (hf : IsSemialgebraicMap f) (hK : IsSemialgebraic K) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (fun x ↦ f x ()) :=
  isDefinableFun_unit_of_isSemialgebraicOn (hf.isSemialgebraicOn hK)

/-- Every global scalar `TauCeti.IsSemialgebraicMap` `(Fin n → ℝ) → (Fin 1 → ℝ)` restricts to a
definable function on any semialgebraic subset `K ⊆ Fin n → ℝ`. -/
theorem isDefinableFun_fin_one_of_isSemialgebraicMap {K : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin 1 → ℝ} (hf : IsSemialgebraicMap f) (hK : IsSemialgebraic K) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (fun x ↦ f x 0) :=
  isDefinableFun_fin_one_of_isSemialgebraicOn (hf.isSemialgebraicOn hK)

/-- For any semialgebraic `S ⊆ Fin n → ℝ` and semialgebraic `K ⊆ Fin n → ℝ`, the Euclidean
point-to-set distance `TauCeti.euclidInfDist S` is definable on `K` in
`Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_euclidInfDist {S K : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hK : IsSemialgebraic K) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (euclidInfDist S) :=
  isDefinableFun_unit_of_isSemialgebraicMap hS.isSemialgebraicMap_euclidInfDist hK

/-- For any semialgebraic `S ⊆ Fin n → ℝ` and semialgebraic `K ⊆ Fin n → ℝ`, the supremum-norm
point-to-set distance `x ↦ Metric.infDist x S` is definable on `K` in
`Real.semialgebraicOMinimalStructure`. -/
theorem isDefinableFun_infDist {S K : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hK : IsSemialgebraic K) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun K (fun x ↦ Metric.infDist x S) :=
  isDefinableFun_unit_of_isSemialgebraicMap hS.isSemialgebraicMap_infDist hK

end DefinableBridges

/-! ### Semialgebraic Łojasiewicz Comparison Inequality -/

section LojasiewiczComparison

variable {n : ℕ}

private lemma isCompact_superlevel_abs {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g K) (t : ℝ) :
    IsCompact {x ∈ K | 1 ≤ t * |g x|} := by
  have hcl : IsClosed {x ∈ K | 1 ≤ t * |g x|} :=
    hK.isClosed.isClosed_le continuousOn_const
      (continuousOn_const.mul (continuous_abs.comp_continuousOn hg))
  exact hK.of_isClosed_subset hcl (sep_subset _ _)

private noncomputable def lojasiewiczRecipMin (K : Set (Fin n → ℝ))
    (f g : (Fin n → ℝ) → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if {x ∈ K | 1 ≤ t * |g x|}.Nonempty then
    (sInf ((fun x ↦ |f x|) '' {x ∈ K | 1 ≤ t * |g x|}))⁻¹
  else 0

private lemma lojasiewiczRecipMin_spec {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {f g : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hfg : ∀ x ∈ K, f x = 0 → g x = 0) (t y : ℝ) :
    y = lojasiewiczRecipMin K f g t ↔
      ((∃ x ∈ K, 1 ≤ t * |g x|) ∧
        (∀ x ∈ K, 1 ≤ t * |g x| → 1 ≤ y * |f x|) ∧
        (∃ x ∈ K, 1 ≤ t * |g x| ∧ y * |f x| = 1)) ∨
      ((¬ ∃ x ∈ K, 1 ≤ t * |g x|) ∧ y = 0) := by
  classical
  let Kt := {x ∈ K | 1 ≤ t * |g x|}
  have hKt_comp : IsCompact Kt := isCompact_superlevel_abs hK hg t
  have hne_iff : Kt.Nonempty ↔ ∃ x ∈ K, 1 ≤ t * |g x| :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.1, hx.2⟩, fun ⟨x, hxK, hxt⟩ ↦ ⟨x, hxK, hxt⟩⟩
  by_cases hne : Kt.Nonempty
  · have hex : ∃ x ∈ K, 1 ≤ t * |g x| := hne_iff.mp hne
    have hf_cont : ContinuousOn (fun x ↦ |f x|) Kt :=
      (continuous_abs.comp_continuousOn hf).mono (sep_subset _ _)
    obtain ⟨x₀, hx₀, hmin⟩ := hKt_comp.exists_isMinOn hne hf_cont
    have hx₀_g : g x₀ ≠ 0 := fun hg0 ↦ by
      have : (1 : ℝ) ≤ 0 := by simpa [hg0] using hx₀.2
      linarith
    have hx₀_f : f x₀ ≠ 0 := fun hf0 ↦ hx₀_g (hfg x₀ hx₀.1 hf0)
    have hm_pos : 0 < |f x₀| := abs_pos.mpr hx₀_f
    have hsInf_eq : sInf ((fun x ↦ |f x|) '' Kt) = |f x₀| := by
      refine le_antisymm (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _⟩
        ⟨x₀, hx₀, rfl⟩) ?_
      exact le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx)
    have hval : lojasiewiczRecipMin K f g t = |f x₀|⁻¹ := by
      change (if {x ∈ K | 1 ≤ t * |g x|}.Nonempty then
        (sInf ((fun x ↦ |f x|) '' {x ∈ K | 1 ≤ t * |g x|}))⁻¹ else 0) = |f x₀|⁻¹
      rw [ite_eq_left hne, hsInf_eq]
    rw [hval]
    refine ⟨fun hy ↦ Or.inl ⟨hex, ?_, x₀, hx₀.1, hx₀.2, ?_⟩, fun h ↦ ?_⟩
    · intro x hxK hxt
      rw [hy]
      have hx_ge : |f x₀| ≤ |f x| := hmin ⟨hxK, hxt⟩
      calc (1 : ℝ) = |f x₀|⁻¹ * |f x₀| := (inv_mul_cancel₀ hm_pos.ne').symm
        _ ≤ |f x₀|⁻¹ * |f x| := mul_le_mul_of_nonneg_left hx_ge (inv_nonneg.mpr hm_pos.le)
    · rw [hy, inv_mul_cancel₀ hm_pos.ne']
    · rcases h with ⟨_, hall, x₁, hx₁K, hx₁t, hyx₁⟩ | ⟨hnot, _⟩
      · have hy_pos : 0 < y := by
          by_contra! hy0
          have : y * |f x₁| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy0 (abs_nonneg _)
          linarith
        have hge1 : 1 ≤ y * |f x₀| := hall x₀ hx₀.1 hx₀.2
        have hle2 : |f x₀| ≤ |f x₁| := hmin ⟨hx₁K, hx₁t⟩
        have hmul_le : y * |f x₀| ≤ y * |f x₁| := mul_le_mul_of_nonneg_left hle2 hy_pos.le
        exact eq_inv_of_mul_eq_one_left (le_antisymm (hmul_le.trans_eq hyx₁) hge1)
      · exact False.elim (hnot hex)
  · have hnot : ¬ ∃ x ∈ K, 1 ≤ t * |g x| := fun h ↦ hne (hne_iff.mpr h)
    have hval : lojasiewiczRecipMin K f g t = 0 := by
      change (if {x ∈ K | 1 ≤ t * |g x|}.Nonempty then
        (sInf ((fun x ↦ |f x|) '' {x ∈ K | 1 ≤ t * |g x|}))⁻¹ else 0) = 0
      exact ite_eq_right hne
    rw [hval]
    exact ⟨fun hy ↦ Or.inr ⟨hnot, hy⟩,
      fun h ↦ h.elim (fun ⟨hex, _⟩ ↦ False.elim (hnot hex)) And.right⟩

private lemma isDefinable_exists_superlevel {D : Real.OMinimalStructure}
    {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : D.IsDefinableFun K g) :
    D.IsDefinable {z : Fin 2 → ℝ | ∃ x ∈ K, 1 ≤ z 0 * |g x|} := by
  let hg_abs := hg.abs
  let σg : Fin (n + 1) → Fin (2 + (n + 1)) := fun i ↦ Fin.natAdd 2 i
  let P : MvPolynomial (Fin (2 + (n + 1))) ℝ := C 1
  let Q : MvPolynomial (Fin (2 + (n + 1))) ℝ :=
    X (Fin.castAdd (n + 1) 0) * X (Fin.natAdd 2 (Fin.last n))
  refine ((hg_abs.preimage_coord σg).inter
    (Real.OMinimalStructure.IsDefinable.poly_le D P Q)).exists_append.of_eq (Set.ext fun z ↦ ?_)
  have hinit : ∀ w : Fin (n + 1) → ℝ, Fin.init (Fin.append z w ∘ σg) = Fin.init w :=
    fun _ ↦ funext fun _ ↦ by simp [Fin.init, σg, Fin.append_right]
  simp only [mem_ofPred_eq, mem_inter_iff, P, Q, map_one, map_mul, eval_X,
    Fin.append_left, Fin.append_right, hinit, σg, Function.comp_apply]
  refine ⟨fun ⟨w, ⟨hwK, hwg⟩, hle⟩ ↦ ⟨Fin.init w, hwK, hwg ▸ hle⟩,
    fun ⟨x, hxK, hle⟩ ↦ ⟨Fin.snoc x |g x|, ?_, ?_⟩⟩
  · rw [Fin.init_snoc, Fin.snoc_last]; exact ⟨hxK, rfl⟩
  · rw [Fin.snoc_last]; exact hle

private lemma isDefinable_exists_superlevel_rel {D : Real.OMinimalStructure}
    {K : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun K f) (hg : D.IsDefinableFun K g)
    {R : Set (Fin (2 + (n + 2)) → ℝ)} (hR : D.IsDefinable R)
    (S : ℝ → ℝ → Prop)
    (hR_spec : ∀ (z : Fin 2 → ℝ) (w : Fin (n + 2) → ℝ),
      Fin.append z w ∈ R ↔ S (z 1) (w (Fin.last (n + 1)))) :
    D.IsDefinable {z : Fin 2 → ℝ | ∃ x ∈ K, 1 ≤ z 0 * |g x| ∧ S (z 1) |f x|} := by
  let hf_abs := hf.abs
  let hg_abs := hg.abs
  let σg : Fin (n + 1) → Fin (2 + (n + 2)) :=
    Fin.lastCases (Fin.natAdd 2 (Fin.castSucc (Fin.last n)))
      (fun i ↦ Fin.natAdd 2 i.castSucc.castSucc)
  let σf : Fin (n + 1) → Fin (2 + (n + 2)) :=
    Fin.lastCases (Fin.natAdd 2 (Fin.last (n + 1)))
      (fun i ↦ Fin.natAdd 2 i.castSucc.castSucc)
  let P₁ : MvPolynomial (Fin (2 + (n + 2))) ℝ := C 1
  let Q₁ : MvPolynomial (Fin (2 + (n + 2))) ℝ :=
    X (Fin.castAdd (n + 2) 0) * X (Fin.natAdd 2 (Fin.castSucc (Fin.last n)))
  refine ((((hg_abs.preimage_coord σg).inter (hf_abs.preimage_coord σf)).inter
    (Real.OMinimalStructure.IsDefinable.poly_le D P₁ Q₁)).inter hR).exists_append.of_eq
    (Set.ext fun z ↦ ?_)
  have hinit_g : ∀ w : Fin (n + 2) → ℝ,
      Fin.init (Fin.append z w ∘ σg) = Fin.init (Fin.init w) :=
    fun _ ↦ funext fun _ ↦ by simp [Fin.init, σg, Fin.append_right]
  have hinit_f : ∀ w : Fin (n + 2) → ℝ,
      Fin.init (Fin.append z w ∘ σf) = Fin.init (Fin.init w) :=
    fun _ ↦ funext fun _ ↦ by simp [Fin.init, σf, Fin.append_right]
  simp only [mem_ofPred_eq, mem_inter_iff, hR_spec, P₁, Q₁, map_one, map_mul, eval_X,
    Fin.append_left, Fin.append_right, hinit_g, hinit_f, σg, σf, Function.comp_apply,
    Fin.lastCases_last]
  refine ⟨fun ⟨w, ⟨⟨⟨hwK, hwg⟩, _, hwf⟩, hle⟩, hS⟩ ↦
      ⟨Fin.init (Fin.init w), hwK, hwg ▸ hle, hwf ▸ hS⟩,
    fun ⟨x, hxK, hle, hS⟩ ↦ ?_⟩
  let w₀ : Fin (n + 1) → ℝ := Fin.snoc x |g x|
  let w₁ : Fin (n + 2) → ℝ := Fin.snoc w₀ |f x|
  refine ⟨w₁, ?_⟩
  have hi1 : Fin.init (Fin.init w₁) = x := by
    dsimp only [w₁, w₀]; rw [Fin.init_snoc, Fin.init_snoc]
  have hl1 : w₁ (Fin.castSucc (Fin.last n)) = |g x| := by
    dsimp only [w₁, w₀]; rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hl2 : w₁ (Fin.last (n + 1)) = |f x| := by
    dsimp only [w₁]; exact Fin.snoc_last ..
  rw [hi1, hl1, hl2]
  exact ⟨⟨⟨⟨hxK, rfl⟩, ⟨hxK, rfl⟩⟩, hle⟩, hS⟩

private lemma isDefinable_exists_superlevel_mul_eq_one {D : Real.OMinimalStructure}
    {K : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun K f) (hg : D.IsDefinableFun K g) :
    D.IsDefinable {z : Fin 2 → ℝ | ∃ x ∈ K, 1 ≤ z 0 * |g x| ∧ z 1 * |f x| = 1} := by
  let P₂ : MvPolynomial (Fin (2 + (n + 2))) ℝ :=
    X (Fin.castAdd (n + 2) 1) * X (Fin.natAdd 2 (Fin.last (n + 1))) - C 1
  refine isDefinable_exists_superlevel_rel hf hg
    (Real.OMinimalStructure.IsDefinable.poly_zero D P₂) (fun y u ↦ y * u = 1) fun z w ↦ ?_
  simp only [mem_ofPred_eq, P₂, map_sub, map_mul, map_one, eval_X, sub_eq_zero,
    Fin.append_left, Fin.append_right]

private lemma isDefinable_forall_superlevel_one_le_mul {D : Real.OMinimalStructure}
    {K : Set (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun K f) (hg : D.IsDefinableFun K g) :
    D.IsDefinable {z : Fin 2 → ℝ | ∀ x ∈ K, 1 ≤ z 0 * |g x| → 1 ≤ z 1 * |f x|} := by
  let P₂ : MvPolynomial (Fin (2 + (n + 2))) ℝ := C 1
  let Q₂ : MvPolynomial (Fin (2 + (n + 2))) ℝ :=
    X (Fin.castAdd (n + 2) 1) * X (Fin.natAdd 2 (Fin.last (n + 1)))
  have hbad := isDefinable_exists_superlevel_rel hf hg
    (Real.OMinimalStructure.IsDefinable.poly_le D P₂ Q₂).compl (fun y u ↦ y * u < 1) fun z w ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le, P₂, Q₂, map_one, map_mul, eval_X,
        Fin.append_left, Fin.append_right]
  exact hbad.compl.of_eq (Set.ext fun z ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_lt])

private lemma isEventuallyDefinableFun_lojasiewiczRecipMin {D : Real.OMinimalStructure}
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf : D.IsDefinableFun K f) (hg : D.IsDefinableFun K g)
    (hfg : ∀ x ∈ K, f x = 0 → g x = 0) :
    D.IsEventuallyDefinableFun (lojasiewiczRecipMin K f g) := by
  refine ⟨0, ?_⟩
  let A := isDefinable_exists_superlevel hg
  let B := isDefinable_forall_superlevel_one_le_mul hf hg
  let C_set := isDefinable_exists_superlevel_mul_eq_one hf hg
  let posRay := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (0 : Fin 2)
  let zeroY := Real.OMinimalStructure.IsDefinable.poly_zero D (X (1 : Fin 2))
  refine (posRay.inter (((A.inter B).inter C_set).union (A.compl.inter zeroY))).of_eq
    (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq, eval_X, Fin.init,
    Fin.castSucc_zero, show (Fin.last 1 : Fin 2) = 1 from rfl]
  refine and_congr_right fun _ ↦ ?_
  rw [lojasiewiczRecipMin_spec hK hf_cont hg_cont hfg (z 0) (z 1), and_assoc]

private lemma pow_le_abs_of_recipMin_bound {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    {f g : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hfg : ∀ x ∈ K, f x = 0 → g x = 0) {N₀ N : ℕ} {T₀ : ℝ}
    (hT₀_ge_one : 1 ≤ T₀) (hN₀_le : N₀ ≤ N)
    (hbound : ∀ t ≥ T₀, |lojasiewiczRecipMin K f g t| ≤ t ^ N₀)
    {x : Fin n → ℝ} (hxK : x ∈ K) (hg0 : g x ≠ 0) (hsmall : |g x| ≤ T₀⁻¹) :
    |g x| ^ N ≤ |f x| := by
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge_one
  have hgx_pos : 0 < |g x| := abs_pos.mpr hg0
  let t : ℝ := |g x|⁻¹
  have ht_ge : T₀ ≤ t := (le_inv_comm₀ hT₀_pos hgx_pos).mpr hsmall
  have ht_ge_one : 1 ≤ t := hT₀_ge_one.trans ht_ge
  let h := lojasiewiczRecipMin K f g
  have hspec := (lojasiewiczRecipMin_spec hK_comp hf_cont hg_cont hfg t (h t)).mp rfl
  have hex_x : 1 ≤ t * |g x| := by rw [inv_mul_cancel₀ hgx_pos.ne']
  rcases hspec with ⟨_, hall, _⟩ | ⟨hnot, _⟩
  · have hht_le_pow : h t ≤ t ^ N :=
      (le_abs_self (h t)).trans ((hbound t ht_ge).trans (pow_le_pow_right₀ ht_ge_one hN₀_le))
    have hge1 : 1 ≤ h t * |f x| := hall x hxK hex_x
    have hmul_ge : 1 ≤ t ^ N * |f x| :=
      hge1.trans (mul_le_mul_of_nonneg_right hht_le_pow (abs_nonneg _))
    calc |g x| ^ N = |g x| ^ N * 1 := (mul_one _).symm
      _ ≤ |g x| ^ N * (t ^ N * |f x|) :=
          mul_le_mul_of_nonneg_left hmul_ge (pow_nonneg hgx_pos.le N)
      _ = (|g x| * t) ^ N * |f x| := by rw [← mul_assoc, ← mul_pow]
      _ = |f x| := by rw [mul_inv_cancel₀ hgx_pos.ne', one_pow, one_mul]
  · exact False.elim (hnot ⟨x, hxK, hex_x⟩)

/-- **Semialgebraic Łojasiewicz Comparison Inequality** (Bochnak–Coste–Roy Proposition 2.6.4 /
Corollary 2.6.7). Let `K ⊆ Fin n → ℝ` be compact and semialgebraic, and let `f, g : (Fin n → ℝ) → ℝ`
be continuous on `K` and definable on `K` in `Real.semialgebraicOMinimalStructure` such that
`f x = 0 → g x = 0` for all `x ∈ K`. Then there exist `c : ℝ` and `N : ℕ` with `0 < c`, `1 ≤ N`,
and `|g x| ^ N ≤ c * |f x|` for all `x ∈ K`. -/
theorem exists_lojasiewicz_of_isSemialgebraic_isCompact {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_semi : IsSemialgebraic K) {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_def : Real.semialgebraicOMinimalStructure.IsDefinableFun K f)
    (hg_def : Real.semialgebraicOMinimalStructure.IsDefinableFun K g)
    (hfg : ∀ x ∈ K, f x = 0 → g x = 0) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧ ∀ x ∈ K, |g x| ^ N ≤ c * |f x| := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, 1, one_pos, le_rfl, fun _ hx ↦ hx.elim⟩
  have hK_def : Real.semialgebraicOMinimalStructure.IsDefinable K :=
    isDefinable_of_isSemialgebraic hK_semi
  let h := lojasiewiczRecipMin K f g
  have hh_def : Real.semialgebraicOMinimalStructure.IsEventuallyDefinableFun h :=
    isEventuallyDefinableFun_lojasiewiczRecipMin hK_comp hf_cont hg_cont
      (hf_def.mono hK_def Subset.rfl) (hg_def.mono hK_def Subset.rfl) hfg
  obtain ⟨N₀, hN₀_ev⟩ := Real.isPolynomiallyBounded_semialgebraicOMinimalStructure h hh_def
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hN₀_ev
  let T₀ : ℝ := max T₁ 1
  have hT₀_ge_one : 1 ≤ T₀ := le_max_right T₁ 1
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le hT₀_ge_one
  have hbound : ∀ t ≥ T₀, |h t| ≤ t ^ N₀ := fun t ht ↦ hT₁ t ((le_max_left T₁ 1).trans ht)
  let N : ℕ := max N₀ 1
  have hN_pos : 1 ≤ N := le_max_right N₀ 1
  have hN₀_le : N₀ ≤ N := le_max_left N₀ 1
  obtain ⟨x_max, _, hg_max⟩ := hK_comp.exists_isMaxOn hK_ne
    (continuous_abs.comp_continuousOn hg_cont)
  let M : ℝ := max (|g x_max|) 1
  have hg_le_M : ∀ x ∈ K, |g x| ≤ M := fun x hx ↦ (hg_max hx).trans (le_max_left _ 1)
  let KT₀ := {x ∈ K | 1 ≤ T₀ * |g x|}
  have hKT₀_comp : IsCompact KT₀ := isCompact_superlevel_abs hK_comp hg_cont T₀
  by_cases hKT₀_ne : KT₀.Nonempty
  · obtain ⟨x_min, hx_min, hf_min⟩ := hKT₀_comp.exists_isMinOn hKT₀_ne
      ((continuous_abs.comp_continuousOn hf_cont).mono (sep_subset _ _))
    have hf_min_pos : 0 < |f x_min| := abs_pos.mpr fun hf0 ↦ by
      have hg0 := hfg x_min hx_min.1 hf0
      have : (1 : ℝ) ≤ 0 := by simpa [hg0] using hx_min.2
      linarith
    let c : ℝ := max 1 (M ^ N / |f x_min|)
    have hc_ge_one : 1 ≤ c := le_max_left 1 _
    refine ⟨c, N, zero_lt_one.trans_le hc_ge_one, hN_pos, fun x hxK ↦ ?_⟩
    by_cases hg0 : g x = 0
    · rw [hg0, abs_zero, zero_pow (by omega)]
      exact mul_nonneg (zero_le_one.trans hc_ge_one) (abs_nonneg _)
    by_cases hsmall : |g x| ≤ T₀⁻¹
    · calc |g x| ^ N
          ≤ |f x| := pow_le_abs_of_recipMin_bound hK_comp hf_cont hg_cont hfg hT₀_ge_one hN₀_le
              hbound hxK hg0 hsmall
        _ = 1 * |f x| := (one_mul _).symm
        _ ≤ c * |f x| := mul_le_mul_of_nonneg_right hc_ge_one (abs_nonneg _)
    · have hgt : T₀⁻¹ < |g x| := lt_of_not_ge hsmall
      have hx_mem : x ∈ KT₀ := ⟨hxK, (inv_le_iff_one_le_mul₀' hT₀_pos).mp hgt.le⟩
      have hf_ge : |f x_min| ≤ |f x| := hf_min hx_mem
      calc |g x| ^ N ≤ M ^ N := pow_le_pow_left₀ (abs_nonneg _) (hg_le_M x hxK) N
        _ = (M ^ N / |f x_min|) * |f x_min| := (div_mul_cancel₀ _ hf_min_pos.ne').symm
        _ ≤ c * |f x| := mul_le_mul (le_max_right 1 _) hf_ge hf_min_pos.le
            (zero_le_one.trans hc_ge_one)
  · refine ⟨1, N, one_pos, hN_pos, fun x hxK ↦ ?_⟩
    by_cases hg0 : g x = 0
    · rw [hg0, abs_zero, zero_pow (by omega)]; exact mul_nonneg zero_le_one (abs_nonneg _)
    have hsmall : |g x| ≤ T₀⁻¹ := by
      by_contra! hgt
      exact hKT₀_ne ⟨x, hxK, (inv_le_iff_one_le_mul₀' hT₀_pos).mp hgt.le⟩
    simpa only [one_mul] using
      pow_le_abs_of_recipMin_bound hK_comp hf_cont hg_cont hfg hT₀_ge_one hN₀_le
        hbound hxK hg0 hsmall

/-- **Semialgebraic Łojasiewicz Comparison Inequality (`TauCeti.IsSemialgebraicOn` form).**
Direct version accepting scalar `TauCeti.IsSemialgebraicOn` functions `(Fin n → ℝ) → Unit → ℝ` on a
compact domain `K`. -/
theorem exists_lojasiewicz_of_isSemialgebraicOn_isCompact {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) {f g : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_semi : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) K)
    (hg_semi : IsSemialgebraicOn (fun x (_ : Unit) ↦ g x) K)
    (hfg : ∀ x ∈ K, f x = 0 → g x = 0) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧ ∀ x ∈ K, |g x| ^ N ≤ c * |f x| :=
  exists_lojasiewicz_of_isSemialgebraic_isCompact hK_comp hf_semi.isSemialgebraic hf_cont hg_cont
    (isDefinableFun_unit_of_isSemialgebraicOn hf_semi)
    (isDefinableFun_unit_of_isSemialgebraicOn hg_semi) hfg

end LojasiewiczComparison

/-! ### Basic Closed Semialgebraic Distance Łojasiewicz Inequality -/

section BasicClosedSet

variable {n s : ℕ}

private lemma isSemialgebraic_basicClosedSet (g : Fin s → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic {x : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i)} := by
  convert IsSemialgebraic.iInter fun i : Fin s ↦ isSemialgebraic_eval_nonneg (g i) using 1
  ext x; simp

private lemma isClosed_basicClosedSet (g : Fin s → MvPolynomial (Fin n) ℝ) :
    IsClosed {x : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i)} := by
  have heq : {x : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i)} =
      ⋂ i : Fin s, {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (g i)} := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_eval (g i))

/-- **Semialgebraic Distance Łojasiewicz Inequality for Closed Semialgebraic Sets.**
Let `S ⊆ Fin n → ℝ` be closed and semialgebraic, let `K ⊆ Fin n → ℝ` be compact and semialgebraic,
and let `f : (Fin n → ℝ) → ℝ` be continuous and definable on `K` such that `f x = 0 → x ∈ S` for all
`x ∈ K`. Then there exist `c₁ : ℕ` (`1 ≤ c₁`) and `c₂ : ℝ` (`0 < c₂`) such that
`euclidInfDist S x ^ c₁ ≤ c₂ * |f x|` for all `x ∈ K`, and at every `x ∈ K` when `S.Nonempty` the
distance `euclidInfDist S x` is attained on `S`. -/
theorem exists_lojasiewicz_euclidInfDist_of_isClosed {S K : Set (Fin n → ℝ)}
    (hS_semi : IsSemialgebraic S) (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hK_comp : IsCompact K) (hK_semi : IsSemialgebraic K) {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f K)
    (hf_def : Real.semialgebraicOMinimalStructure.IsDefinableFun K f)
    (hf_zero : ∀ x ∈ K, f x = 0 → x ∈ S) :
    ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 0 < c₂ ∧
      (∀ x ∈ K, (∃ y ∈ S, euclidInfDist S x = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y)) ∧
        euclidInfDist S x ^ c₁ ≤ c₂ * |f x|) := by
  obtain ⟨c₂, c₁, hc₂, hc₁, hbound⟩ :=
    exists_lojasiewicz_of_isSemialgebraic_isCompact hK_comp hK_semi hf_cont
      (continuous_euclidInfDist S).continuousOn hf_def
      (isDefinableFun_euclidInfDist hS_semi hK_semi)
      (fun x hxK hf0 ↦ euclidInfDist_eq_zero_of_mem (hf_zero x hxK hf0))
  refine ⟨c₁, c₂, hc₁, hc₂, fun x hxK ↦ ⟨exists_mem_euclidInfDist_eq_dist_of_isClosed hS_ne
    hS_closed x, ?_⟩⟩
  have hb := hbound x hxK
  rwa [abs_of_nonneg (euclidInfDist_nonneg S x)] at hb

/-- **Basic Closed Semialgebraic Distance Łojasiewicz Inequality (Sum Form).**
Let `g : Fin s → MvPolynomial (Fin n) ℝ`, let `S := {x | ∀ i, 0 ≤ MvPolynomial.eval x (g i)}` be
nonempty, and let `K ⊆ Fin n → ℝ` be compact and semialgebraic. Then there exist `c₁ : ℕ` (`1 ≤ c₁`)
and `c₂ : ℝ` (`0 < c₂`) such that for all `x ∈ K`,
`euclidInfDist S x ^ c₁ ≤ c₂ * ∑ i : Fin s, max (-(MvPolynomial.eval x (g i))) 0`. -/
theorem exists_lojasiewicz_basicClosedSet_sum (g : Fin s → MvPolynomial (Fin n) ℝ)
    (hS_ne : {x : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i)}.Nonempty)
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_semi : IsSemialgebraic K) :
    ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ K, euclidInfDist {y : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval y (g i)} x ^ c₁ ≤
        c₂ * ∑ i : Fin s, max (-(MvPolynomial.eval x (g i))) 0 := by
  let viol : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin s, max (-(MvPolynomial.eval x (g i))) 0
  have hviol_nonneg : ∀ x, 0 ≤ viol x := fun x ↦
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
  have hviol_cont : ContinuousOn viol K := by
    have hsum_cont : ∀ u : Finset (Fin s),
        Continuous (fun x : Fin n → ℝ ↦ ∑ i ∈ u, max (-(MvPolynomial.eval x (g i))) 0) := by
      intro u
      induction u using Finset.induction with
      | empty => simpa using continuous_const
      | insert a u ha ih =>
        have hfun : (fun x : Fin n → ℝ ↦ ∑ i ∈ insert a u, max (-(MvPolynomial.eval x (g i))) 0) =
            (fun x ↦ max (-(MvPolynomial.eval x (g a))) 0 +
              ∑ i ∈ u, max (-(MvPolynomial.eval x (g i))) 0) :=
          funext fun _ ↦ Finset.sum_insert ha
        rw [hfun]
        exact ((continuous_eval (g a)).neg.max continuous_const).add ih
    exact (hsum_cont Finset.univ).continuousOn
  have hviol_def : Real.semialgebraicOMinimalStructure.IsDefinableFun K viol :=
    Real.OMinimalStructure.IsDefinableFun.sum (isDefinable_of_isSemialgebraic hK_semi) Finset.univ
      fun i _ ↦ (isDefinableFun_eval_of_isSemialgebraic hK_semi (g i)).neg.max
        (.const (isDefinable_of_isSemialgebraic hK_semi) 0)
  have hzero : ∀ x ∈ K, viol x = 0 → ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i) :=
    fun x _ hv0 i ↦ by
      have hi : max (-(MvPolynomial.eval x (g i))) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          fun j _ ↦ le_max_right (-(MvPolynomial.eval x (g j))) 0).mp hv0 i (Finset.mem_univ i)
      have hle : -(MvPolynomial.eval x (g i)) ≤ 0 := by rw [← hi]; exact le_max_left _ 0
      linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ :=
    exists_lojasiewicz_euclidInfDist_of_isClosed (isSemialgebraic_basicClosedSet g)
      (isClosed_basicClosedSet g) hS_ne hK_comp hK_semi hviol_cont hviol_def hzero
  refine ⟨c₁, c₂, hc₁, hc₂, fun x hxK ↦ ?_⟩
  have hb := (hbound x hxK).2
  rwa [abs_of_nonneg (hviol_nonneg x)] at hb

/-- **Basic Closed Semialgebraic Distance Łojasiewicz Inequality (Active-Constraint Form).**
Let `g : Fin s → MvPolynomial (Fin n) ℝ`, let `S := {x | ∀ i, 0 ≤ MvPolynomial.eval x (g i)}` be
nonempty, and let `K ⊆ Fin n → ℝ` be compact and semialgebraic. Then there exist `c₁ : ℕ` (`1 ≤ c₁`)
and `c₂ : ℝ` (`0 < c₂`) such that for every `x ∈ K \ S`, there is an index `i : Fin s` with
`MvPolynomial.eval x (g i) < 0` and `euclidInfDist S x ^ c₁ ≤ -c₂ * MvPolynomial.eval x (g i)`. -/
theorem exists_lojasiewicz_basicClosedSet (g : Fin s → MvPolynomial (Fin n) ℝ)
    (hS_ne : {x : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i)}.Nonempty)
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_semi : IsSemialgebraic K) :
    ∃ (c₁ : ℕ) (c₂ : ℝ), 1 ≤ c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ K, x ∉ {y : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval y (g i)} →
        ∃ i : Fin s, MvPolynomial.eval x (g i) < 0 ∧
          euclidInfDist {y : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval y (g i)} x ^ c₁ ≤
            -c₂ * MvPolynomial.eval x (g i) := by
  obtain ⟨c₁, c₀, hc₁, hc₀, hsum⟩ :=
    exists_lojasiewicz_basicClosedSet_sum g hS_ne hK_comp hK_semi
  rcases eq_or_ne s 0 with rfl | hs_ne
  · refine ⟨c₁, c₀, hc₁, hc₀, fun x _ hxS ↦ False.elim (hxS fun i ↦ i.elim0)⟩
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs_ne)
  have : Nonempty (Fin s) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hs_ne)
  refine ⟨c₁, c₀ * s, hc₁, mul_pos hc₀ hs_pos, fun x hxK hxS ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, MvPolynomial.eval x (g i) < 0 := by
    by_contra! hall; exact hxS hall
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin s ↦ max (-(MvPolynomial.eval x (g i))) 0) Finset.univ_nonempty
  have hi_max_pos : 0 < max (-(MvPolynomial.eval x (g i_max))) 0 :=
    (lt_max_of_lt_left (neg_pos.mpr hi₀)).trans_le (hmax i₀ (Finset.mem_univ i₀))
  have hgi_neg : MvPolynomial.eval x (g i_max) < 0 := by
    by_contra! hge
    have : max (-(MvPolynomial.eval x (g i_max))) 0 = 0 := max_eq_right (neg_nonpos.mpr hge)
    linarith
  have hmax_eq : max (-(MvPolynomial.eval x (g i_max))) 0 = -(MvPolynomial.eval x (g i_max)) :=
    max_eq_left (neg_pos.mpr hgi_neg).le
  refine ⟨i_max, hgi_neg, ?_⟩
  calc euclidInfDist {y : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval y (g i)} x ^ c₁
      ≤ c₀ * ∑ i : Fin s, max (-(MvPolynomial.eval x (g i))) 0 := hsum x hxK
    _ ≤ c₀ * ∑ _i : Fin s, max (-(MvPolynomial.eval x (g i_max))) 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hmax i hi) hc₀.le
    _ = -(c₀ * s) * MvPolynomial.eval x (g i_max) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmax_eq]; ring

/-- **Basic Closed Semialgebraic Distance Łojasiewicz Inequality (`Real.rpow` Form).**
Real-exponent corollary providing `c₁ > 0` and `c₂ > 0` with
`euclidInfDist S x ^ c₁ ≤ -c₂ * MvPolynomial.eval x (g i)` for any `x ∈ K \ S`. -/
theorem exists_lojasiewicz_basicClosedSet_rpow (g : Fin s → MvPolynomial (Fin n) ℝ)
    (hS_ne : {x : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval x (g i)}.Nonempty)
    {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) (hK_semi : IsSemialgebraic K) :
    ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ K, x ∉ {y : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval y (g i)} →
        ∃ i : Fin s, MvPolynomial.eval x (g i) < 0 ∧
          euclidInfDist {y : Fin n → ℝ | ∀ i : Fin s, 0 ≤ MvPolynomial.eval y (g i)} x ^ c₁ ≤
            -c₂ * MvPolynomial.eval x (g i) := by
  obtain ⟨n₁, c₂, hn₁, hc₂, h⟩ := exists_lojasiewicz_basicClosedSet g hS_ne hK_comp hK_semi
  refine ⟨(n₁ : ℝ), c₂, by exact_mod_cast hn₁, hc₂, fun x hxK hxS ↦ ?_⟩
  obtain ⟨i, hgi, hle⟩ := h x hxK hxS
  exact ⟨i, hgi, by rwa [Real.rpow_natCast]⟩

end BasicClosedSet

/-! ### Explicit Witnesses and Non-Compactness Sharpness -/

section Witnesses

private lemma isCompact_and_isSemialgebraic_Icc_fin_one (a b : ℝ) :
    IsCompact {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} ∧
      IsSemialgebraic {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by
  have heq : {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} =
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc a b := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  rw [heq]
  exact ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc,
    isDefinable_semialgebraic_iff.mp (Real.OMinimalStructure.isDefinable_pi_Icc _ _ _)⟩

/-- Positive witness for the semialgebraic Łojasiewicz comparison inequality on `K = [-1, 1]` in
`Fin 1 → ℝ`: for `g(x) = x 0` and `f(x) = (x 0)^2`, `K` is compact and semialgebraic and
`|g x| ^ 2 ≤ 1 * |f x|` holds on `K` (whereas exponent `N = 1` fails for every `c > 0`). -/
theorem lojasiewicz_sq_witness_Icc_fin_one :
    let K : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    IsCompact K ∧ IsSemialgebraic K ∧
      (∀ x ∈ K, |x 0| ^ 2 ≤ 1 * |(x 0) ^ 2|) ∧
      ¬ ∃ c > (0 : ℝ), ∀ x ∈ K, |x 0| ^ 1 ≤ c * |(x 0) ^ 2| := by
  intro K
  obtain ⟨hK_comp, hK_semi⟩ := isCompact_and_isSemialgebraic_Icc_fin_one (-1) 1
  refine ⟨hK_comp, hK_semi, fun x _ ↦ by rw [one_mul, sq_abs, abs_sq], ?_⟩
  rintro ⟨c, hc, hbound⟩
  let t : ℝ := min (1 / 2) (1 / (2 * c))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hxK : (![t] : Fin 1 → ℝ) ∈ K := by
    change -1 ≤ (![t] : Fin 1 → ℝ) 0 ∧ (![t] : Fin 1 → ℝ) 0 ≤ 1
    simp only [Matrix.cons_val_zero]
    exact ⟨by linarith, ht_le_one⟩
  have hb := hbound ![t] hxK
  simp only [Matrix.cons_val_zero, pow_one, abs_of_pos ht_pos, abs_sq] at hb
  have htc : t ≤ 1 / (2 * c) := min_le_right _ _
  have hmul : c * t ≤ 1 / 2 := by
    calc c * t ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left htc hc.le
      _ = 1 / 2 := by field_simp
  nlinarith

/-- Positive witness for the basic closed semialgebraic distance Łojasiewicz inequality on
`K = [-2, 2]` in `Fin 1 → ℝ` for the basic closed interval `S = {x | 0 ≤ 1 - (x 0)^2} = [-1, 1]`:
`S` is nonempty, `K` is compact and semialgebraic, and `euclidInfDist S x ≤ -(1 - (x 0)^2)` for all
`x ∈ K \ S`. -/
theorem lojasiewicz_basicClosedSet_witness_Icc_fin_one :
    let g : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ C 1 - X 0 ^ 2
    let S : Set (Fin 1 → ℝ) := {x | ∀ i : Fin 1, 0 ≤ MvPolynomial.eval x (g i)}
    let K : Set (Fin 1 → ℝ) := {x | -2 ≤ x 0 ∧ x 0 ≤ 2}
    S.Nonempty ∧ IsCompact K ∧ IsSemialgebraic K ∧
      ∀ x ∈ K, x ∉ S → euclidInfDist S x ^ 1 ≤ -(MvPolynomial.eval x (g 0)) := by
  intro g S K
  have hS_ne : S.Nonempty := ⟨0, fun _ ↦ by simp [g]⟩
  obtain ⟨hK_comp, hK_semi⟩ := isCompact_and_isSemialgebraic_Icc_fin_one (-2) 2
  refine ⟨hS_ne, hK_comp, hK_semi, fun x _ hxS ↦ ?_⟩
  have hx_lt : 1 < (x 0) ^ 2 := by
    by_contra! hle
    exact hxS fun _ ↦ by simp [g, sub_nonneg, hle]
  have habs_gt : 1 < |x 0| := by
    by_contra! hle
    have : |x 0| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, one_pow] at this; linarith
  let y : Fin 1 → ℝ := if 0 ≤ x 0 then ![1] else ![-1]
  have hyS : y ∈ S := fun _ ↦ by
    by_cases h0 : 0 ≤ x 0 <;> simp [y, h0, g]
  have hdist_le : euclidInfDist S x ≤ |x 0| - 1 := by
    rw [euclidInfDist_def]
    calc Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' S)
        ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) :=
          Metric.infDist_le_dist_of_mem (mem_image_of_mem (WithLp.toLp 2) hyS)
      _ = |x 0 - y 0| := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
      _ = |x 0| - 1 := by
          by_cases h0 : 0 ≤ x 0
          · have hx1 : 1 < x 0 := by rwa [abs_of_nonneg h0] at habs_gt
            simp only [y, h0, ↓reduceIte, Matrix.cons_val_zero, abs_of_nonneg h0]
            exact abs_of_pos (by linarith)
          · push Not at h0
            have hx1 : x 0 < -1 := by
              rw [abs_of_neg h0] at habs_gt; linarith
            simp only [y, not_le.mpr h0, ↓reduceIte, Matrix.cons_val_zero, sub_neg_eq_add,
              abs_of_neg h0]
            rw [abs_of_neg (by linarith)]; ring
  calc euclidInfDist S x ^ 1
      ≤ |x 0| - 1 := by simpa only [pow_one] using hdist_le
    _ ≤ (x 0) ^ 2 - 1 := by nlinarith [sq_abs (x 0)]
    _ = -(MvPolynomial.eval x (g 0)) := by simp [g]

/-- **Sharpness of compactness in the semialgebraic Łojasiewicz comparison inequality.**
On the non-compact semialgebraic domain `Set.univ : Set (Fin 2 → ℝ)`, the polynomial functions
`f(x) = (x 0 * x 1 - 1)^2 + (x 0)^2` and `g(x) = 1` are continuous and definable, and
`∀ x, f x = 0 → g x = 0` holds (since `f x > 0` everywhere on `ℝ²`), yet there do **not** exist
`c > 0` and `N ≥ 1` with `|g x| ^ N ≤ c * |f x|` for all `x ∈ ℝ²`. -/
theorem not_exists_lojasiewicz_univ_fin_two :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 * x 1 - 1) ^ 2 + (x 0) ^ 2
    let g : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    IsSemialgebraic (Set.univ : Set (Fin 2 → ℝ)) ∧
      Continuous f ∧ Continuous g ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f ∧
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ g ∧
      (∀ x : Fin 2 → ℝ, f x = 0 → g x = 0) ∧
      ¬ ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧ ∀ x : Fin 2 → ℝ, |g x| ^ N ≤ c * |f x| := by
  intro f g
  have hf_poly : f = fun x ↦ MvPolynomial.eval x ((X 0 * X 1 - C 1) ^ 2 + X 0 ^ 2) := by
    ext x; simp [f]
  have hf_pos : ∀ x : Fin 2 → ℝ, 0 < f x := fun x ↦ by
    by_cases hx0 : x 0 = 0
    · dsimp only [f]; rw [hx0]; norm_num
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx0)
  refine ⟨isSemialgebraic_univ, ?_, continuous_const, ?_,
    Real.OMinimalStructure.IsDefinableFun.const
      (isDefinable_of_isSemialgebraic isSemialgebraic_univ) 1,
    fun x h0 ↦ absurd h0 (hf_pos x).ne', ?_⟩
  · rw [hf_poly]; exact continuous_eval _
  · rw [hf_poly]; exact isDefinableFun_eval_of_isSemialgebraic isSemialgebraic_univ _
  · rintro ⟨c, N, hc, _, hbound⟩
    let t : ℝ := Real.sqrt (2 * c)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    let x : Fin 2 → ℝ := ![t⁻¹, t]
    have hfx : f x = (2 * c)⁻¹ := by
      dsimp only [f, x]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inv_mul_cancel₀ ht_pos.ne', sub_self]
      rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
    have hb := hbound x
    simp only [g, abs_one, one_pow, hfx, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * c))]
      at hb
    have h12 : c * (2 * c)⁻¹ = 1 / 2 := by field_simp
    linarith

end Witnesses

end RealAlgebraic
