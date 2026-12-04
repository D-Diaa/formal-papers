module

public import PaperLib.Analysis.BanachLocalTheory.SzlenkIndex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Compactness.Compact

/-!
# Submultiplicativity of the Weak$^*$ Szlenk Index

This file proves Lancien's submultiplicativity property and the resulting polynomial growth bound
for the weak$^*$ Szlenk derivations of the closed unit ball of the dual of a normed space over
`𝕜` (`[RCLike 𝕜]`), under standard Lean axioms.

## Main results

* `PaperLib.NormedSpace.exists_szlenkIter_nat_eq_empty_of_szlenkIndex_le_omega`: if the Szlenk
  index of `X` is at most `ω₀`, then for every `ε > 0` some finite `ε`-Szlenk derivation of the
  dual closed unit ball is empty.
* `PaperLib.NormedSpace.inter_szlenkIter_nat`: finite Szlenk derivations commute with intersection
  by a weak$^*$-open set.
* `PaperLib.NormedSpace.image_affine_szlenkIter_nat`: finite Szlenk derivations are equivariant
  under positive homotheties and translations in `WeakDual 𝕜 X`.
* `PaperLib.NormedSpace.szlenkIter_nat_add`: finite Szlenk derivations satisfy the semigroup law.
* `PaperLib.NormedSpace.szlenkIter_mul_subset_szlenkDeriv` and
  `PaperLib.NormedSpace.szlenkIter_mul_subset_szlenkIter`: Lancien's multiplicative nesting of
  finite Szlenk derivations.
* `PaperLib.NormedSpace.szlenkIter_mul_eq_empty`: Lancien's submultiplicativity for finite Szlenk
  derivations of the dual closed unit ball.
* `PaperLib.NormedSpace.exists_pow_szlenkIter_eq_empty_of_szlenkIndex_le_omega`: polynomial
  (exponential in `k` at scale `2^{-(k+1)}`) emptying bound when the Szlenk index is at most `ω₀`.
* `PaperLib.NormedSpace.neg_mem_szlenkIter_nat`: symmetry of finite Szlenk derivations of the dual
  closed unit ball under negation.

## References

* G. Lancien, *On the Szlenk index and the weak$^*$-dentability index*, Quart. J. Math. Oxford
  Ser. (2) 47 (1996), no. 185, 59–71.
* G. Lancien, *A survey on the Szlenk index and some of its applications*, RACSAM Rev. R. Acad.
  Cienc. Exactas Fís. Nat. Ser. A Mat. 100 (2006), no. 1–2, 209–235.
-/

public section

noncomputable section

open Filter Topology NormedSpace

namespace PaperLib.NormedSpace

universe u

private theorem isCompact_weakStarClosedUnitBall (𝕜 : Type*) (X : Type u)
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsCompact (weakStarClosedUnitBall 𝕜 X) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hEq : weakStarClosedUnitBall 𝕜 X =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
    ext w
    simp [mem_weakStarClosedUnitBall_iff, Metric.mem_closedBall, dist_zero_right]
  rw [hEq]
  exact WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1

private theorem isClosed_weakStarClosedUnitBall (𝕜 : Type*) (X : Type u)
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsClosed (weakStarClosedUnitBall 𝕜 X) :=
  (isCompact_weakStarClosedUnitBall 𝕜 X).isClosed

/-- If the Szlenk index of `X` is at most `ω₀`, then for every `ε > 0` some finite `ε`-Szlenk
derivation of the weak$^*$ closed unit ball is empty. -/
theorem exists_szlenkIter_nat_eq_empty_of_szlenkIndex_le_omega {𝕜 : Type*} {X : Type u}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hSz : szlenkIndex 𝕜 X ≤ (Ordinal.omega0 : WithTop Ordinal.{u})) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u}) = ∅ := by
  by_contra h
  push Not at h
  have hne : ∀ n : ℕ, (szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u})).Nonempty := h
  have hB_compact := isCompact_weakStarClosedUnitBall 𝕜 X
  have hB_closed := isClosed_weakStarClosedUnitBall 𝕜 X
  have hDir : Directed (· ⊇ ·)
      (fun n : ℕ ↦ szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u})) := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · exact szlenkIter_antitone_ord (Nat.cast_le.mpr (le_max_left a b))
    · exact szlenkIter_antitone_ord (Nat.cast_le.mpr (le_max_right a b))
  have hInter :
      (⋂ n : ℕ, szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u})).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun n : ℕ ↦ szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u}))
      hDir hne
      (fun n ↦ isCompact_szlenkIter hB_compact (n : Ordinal.{u}))
      (fun n ↦ isClosed_szlenkIter hB_closed (n : Ordinal.{u}))
  have hOmega :
      szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (Ordinal.omega0 : Ordinal.{u}) =
        ⋂ n : ℕ, szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u}) := by
    rw [szlenkIter_limit 𝕜 ε (weakStarClosedUnitBall 𝕜 X) Ordinal.isSuccLimit_omega0]
    ext w
    simp only [Set.mem_iInter, Subtype.forall, Ordinal.lt_omega0]
    exact ⟨fun hw n ↦ hw (n : Ordinal.{u}) ⟨n, rfl⟩,
      fun hw β ⟨n, hn⟩ ↦ hn ▸ hw n⟩
  have hOmega_ne :
      (szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (Ordinal.omega0 : Ordinal.{u})).Nonempty :=
    hOmega ▸ hInter
  have hLt : (Ordinal.omega0 : WithTop Ordinal.{u}) < szlenkIndex 𝕜 X :=
    lt_szlenkIndex_iff.mpr ⟨ε, hε, hOmega_ne⟩
  exact not_lt_of_ge hSz hLt

private theorem inter_szlenkDeriv {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {V A : Set (WeakDual 𝕜 X)} (hV : IsOpen V)
    (η : ℝ) :
    V ∩ szlenkDeriv 𝕜 η A = szlenkDeriv 𝕜 η (V ∩ A) := by
  ext w
  simp only [Set.mem_inter_iff, mem_szlenkDeriv_iff]
  constructor
  · rintro ⟨hwV, hwA, h⟩
    refine ⟨⟨hwV, hwA⟩, fun W hW ↦ ?_⟩
    obtain ⟨u, ⟨⟨huW, huV⟩, huA⟩, v, ⟨⟨hvW, hvV⟩, hvA⟩, huv⟩ :=
      h (W ∩ V) (Filter.inter_mem hW (hV.mem_nhds hwV))
    exact ⟨u, ⟨huW, huV, huA⟩, v, ⟨hvW, hvV, hvA⟩, huv⟩
  · rintro ⟨⟨hwV, hwA⟩, h⟩
    refine ⟨hwV, hwA, fun W hW ↦ ?_⟩
    obtain ⟨u, ⟨huW, -, huA⟩, v, ⟨hvW, -, hvA⟩, huv⟩ := h W hW
    exact ⟨u, ⟨huW, huA⟩, v, ⟨hvW, hvA⟩, huv⟩

/-- Finite Szlenk derivations commute with intersection by a weak$^*$-open set. -/
theorem inter_szlenkIter_nat {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {V A : Set (WeakDual 𝕜 X)} (hV : IsOpen V)
    (η : ℝ) (k : ℕ) :
    V ∩ szlenkIter 𝕜 η A (k : Ordinal.{u}) = szlenkIter 𝕜 η (V ∩ A) (k : Ordinal.{u}) := by
  induction k with
  | zero =>
    simp [szlenkIter_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, szlenkIter_add_one, szlenkIter_add_one,
      inter_szlenkDeriv hV, ih]

private theorem image_homeomorph_szlenkDeriv {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : WeakDual 𝕜 X ≃ₜ WeakDual 𝕜 X)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ u v : WeakDual 𝕜 X,
      ‖WeakDual.toStrongDual (e u) - WeakDual.toStrongDual (e v)‖ =
        c * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖)
    (δ : ℝ) (S : Set (WeakDual 𝕜 X)) :
    e '' szlenkDeriv 𝕜 δ S = szlenkDeriv 𝕜 (c * δ) (e '' S) := by
  ext y
  rw [e.image_eq_preimage_symm, Set.mem_preimage, mem_szlenkDeriv_iff, mem_szlenkDeriv_iff]
  have hS : e.symm y ∈ S ↔ y ∈ e '' S := by
    rw [e.image_eq_preimage_symm, Set.mem_preimage]
  constructor
  · rintro ⟨hyS, h⟩
    refine ⟨hS.mp hyS, fun V hV ↦ ?_⟩
    have hV' : e ⁻¹' V ∈ 𝓝 (e.symm y) := by
      rw [← e.apply_symm_apply y] at hV
      exact e.continuous.continuousAt.preimage_mem_nhds hV
    obtain ⟨u, ⟨huV, huS⟩, v, ⟨hvV, hvS⟩, huv⟩ := h (e ⁻¹' V) hV'
    refine ⟨e u, ⟨huV, u, huS, rfl⟩, e v, ⟨hvV, v, hvS, rfl⟩, ?_⟩
    rw [he u v]
    exact mul_lt_mul_of_pos_left huv hc
  · rintro ⟨hyS, h⟩
    refine ⟨hS.mpr hyS, fun U hU ↦ ?_⟩
    have hU' : e.symm ⁻¹' U ∈ 𝓝 y :=
      e.symm.continuous.continuousAt.preimage_mem_nhds hU
    obtain ⟨u', ⟨hu'U, u, huS, rfl⟩, v', ⟨hv'U, v, hvS, rfl⟩, huv⟩ := h (e.symm ⁻¹' U) hU'
    have huU : u ∈ U := by simpa using hu'U
    have hvU : v ∈ U := by simpa using hv'U
    rw [he u v] at huv
    exact ⟨u, ⟨huU, huS⟩, v, ⟨hvU, hvS⟩, lt_of_mul_lt_mul_left huv hc.le⟩

private theorem image_homeomorph_szlenkIter_nat {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : WeakDual 𝕜 X ≃ₜ WeakDual 𝕜 X)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ u v : WeakDual 𝕜 X,
      ‖WeakDual.toStrongDual (e u) - WeakDual.toStrongDual (e v)‖ =
        c * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖)
    (δ : ℝ) (S : Set (WeakDual 𝕜 X)) (k : ℕ) :
    e '' szlenkIter 𝕜 δ S (k : Ordinal.{u}) = szlenkIter 𝕜 (c * δ) (e '' S) (k : Ordinal.{u}) := by
  induction k with
  | zero =>
    simp [szlenkIter_zero]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, szlenkIter_add_one, szlenkIter_add_one,
      image_homeomorph_szlenkDeriv e hc he, ih]

private def affineWeakDualHomeomorph {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (w : WeakDual 𝕜 X) {c : ℝ} (hc : 0 < c) :
    WeakDual 𝕜 X ≃ₜ WeakDual 𝕜 X where
  toFun z := w + (c : 𝕜) • z
  invFun z := ((c : 𝕜)⁻¹) • (z - w)
  left_inv z := by
    have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc', one_smul]
  right_inv z := by
    have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hc', one_smul, add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_const_smul (c : 𝕜))
  continuous_invFun := (continuous_const_smul ((c : 𝕜)⁻¹)).comp (continuous_id.sub continuous_const)

private theorem toStrongDual_affine_sub_norm {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (w : WeakDual 𝕜 X) {c : ℝ} (hc : 0 < c)
    (u v : WeakDual 𝕜 X) :
    ‖WeakDual.toStrongDual (w + (c : 𝕜) • u) - WeakDual.toStrongDual (w + (c : 𝕜) • v)‖ =
      c * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ := by
  have hsub : WeakDual.toStrongDual (w + (c : 𝕜) • u) - WeakDual.toStrongDual (w + (c : 𝕜) • v) =
      (c : 𝕜) • (WeakDual.toStrongDual u - WeakDual.toStrongDual v) := by
    rw [map_add, map_add, map_smul, map_smul, add_sub_add_left_eq_sub, ← smul_sub]
  rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]

/-- Finite Szlenk derivations are equivariant under positive homotheties and translations in
`WeakDual 𝕜 X`. -/
theorem image_affine_szlenkIter_nat {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (w : WeakDual 𝕜 X) {c : ℝ} (hc : 0 < c)
    (δ : ℝ) (S : Set (WeakDual 𝕜 X)) (k : ℕ) :
    (fun z : WeakDual 𝕜 X ↦ w + (c : 𝕜) • z) '' szlenkIter 𝕜 δ S (k : Ordinal.{u}) =
      szlenkIter 𝕜 (c * δ) ((fun z : WeakDual 𝕜 X ↦ w + (c : 𝕜) • z) '' S) (k : Ordinal.{u}) := by
  let e : WeakDual 𝕜 X ≃ₜ WeakDual 𝕜 X := affineWeakDualHomeomorph w hc
  have hcoe : (e : WeakDual 𝕜 X → WeakDual 𝕜 X) = fun z ↦ w + (c : 𝕜) • z := rfl
  rw [← hcoe]
  exact image_homeomorph_szlenkIter_nat e hc (toStrongDual_affine_sub_norm w hc) δ S k

/-- Finite Szlenk derivations satisfy the additive semigroup law. -/
theorem szlenkIter_nat_add {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (ε : ℝ) (K : Set (WeakDual 𝕜 X)) (a b : ℕ) :
    szlenkIter 𝕜 ε K ((a + b : ℕ) : Ordinal.{u}) =
      szlenkIter 𝕜 ε (szlenkIter 𝕜 ε K (a : Ordinal.{u})) (b : Ordinal.{u}) := by
  induction b with
  | zero =>
    simp [szlenkIter_zero]
  | succ b ih =>
    rw [← add_assoc, Nat.cast_add, Nat.cast_one, szlenkIter_add_one, ih,
      Nat.cast_add, Nat.cast_one, szlenkIter_add_one]

/-- If the `m`-th `δ`-Szlenk derivation of the dual closed unit ball is empty, then the `m`-th
`(ε * δ)`-Szlenk derivation of any set `K` is contained in its first `ε`-Szlenk derivation. -/
theorem szlenkIter_mul_subset_szlenkDeriv {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ε δ : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : szlenkIter 𝕜 δ (weakStarClosedUnitBall 𝕜 X) (m : Ordinal.{u}) = ∅)
    (K : Set (WeakDual 𝕜 X)) :
    szlenkIter 𝕜 (ε * δ) K (m : Ordinal.{u}) ⊆ szlenkDeriv 𝕜 ε K := by
  intro w hw
  have hwK : w ∈ K := by
    have hsub := szlenkIter_antitone_ord (ε := ε * δ) (K := K) (zero_le (a := (m : Ordinal.{u})))
    rw [szlenkIter_zero] at hsub
    exact hsub hw
  by_contra hwNot
  rw [mem_szlenkDeriv_iff] at hwNot
  push Not at hwNot
  obtain ⟨U, hU, hUdiam⟩ := hwNot hwK
  let V : Set (WeakDual 𝕜 X) := interior U
  have hV_open : IsOpen V := isOpen_interior
  have hwV : w ∈ V := mem_interior_iff_mem_nhds.mpr hU
  have hV_sub_U : V ⊆ U := interior_subset
  have hSub : V ∩ K ⊆
      (fun z : WeakDual 𝕜 X ↦ w + (ε : 𝕜) • z) '' weakStarClosedUnitBall 𝕜 X := by
    intro u ⟨huV, huK⟩
    have hε' : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε.ne'
    refine ⟨((ε : 𝕜)⁻¹) • (u - w), ?_, ?_⟩
    · rw [mem_weakStarClosedUnitBall_iff]
      have hnorm : ‖WeakDual.toStrongDual (((ε : 𝕜)⁻¹) • (u - w))‖ =
          ε⁻¹ * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual w‖ := by
        rw [map_smul, map_sub, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hε]
      rw [hnorm]
      have hle : ‖WeakDual.toStrongDual u - WeakDual.toStrongDual w‖ ≤ ε :=
        hUdiam u ⟨hV_sub_U huV, huK⟩ w ⟨hV_sub_U hwV, hwK⟩
      calc
        ε⁻¹ * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual w‖ ≤ ε⁻¹ * ε :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hε.le)
        _ = 1 := inv_mul_cancel₀ hε.ne'
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hε', one_smul, add_sub_cancel]
  have hwMem : w ∈ szlenkIter 𝕜 (ε * δ) (V ∩ K) (m : Ordinal.{u}) := by
    rw [← inter_szlenkIter_nat hV_open]
    exact ⟨hwV, hw⟩
  have hwImg : w ∈ (fun z : WeakDual 𝕜 X ↦ w + (ε : 𝕜) • z) ''
      szlenkIter 𝕜 δ (weakStarClosedUnitBall 𝕜 X) (m : Ordinal.{u}) := by
    rw [image_affine_szlenkIter_nat w hε]
    exact szlenkIter_mono hSub (m : Ordinal.{u}) hwMem
  rw [hm, Set.image_empty] at hwImg
  exact hwImg

/-- Multiplicative nesting of finite Szlenk derivations: if the `m`-th `δ`-Szlenk derivation of the
dual closed unit ball is empty, then the `(m * n)`-th `(ε * δ)`-Szlenk derivation of `K` is
contained in its `n`-th `ε`-Szlenk derivation. -/
theorem szlenkIter_mul_subset_szlenkIter {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ε δ : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : szlenkIter 𝕜 δ (weakStarClosedUnitBall 𝕜 X) (m : Ordinal.{u}) = ∅)
    (K : Set (WeakDual 𝕜 X)) (n : ℕ) :
    szlenkIter 𝕜 (ε * δ) K ((m * n : ℕ) : Ordinal.{u}) ⊆ szlenkIter 𝕜 ε K (n : Ordinal.{u}) := by
  induction n with
  | zero =>
    simp [szlenkIter_zero]
  | succ n ih =>
    have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [hmul, szlenkIter_nat_add, Nat.cast_add, Nat.cast_one, szlenkIter_add_one]
    exact (szlenkIter_mono ih (m : Ordinal.{u})).trans
      (szlenkIter_mul_subset_szlenkDeriv hε hm (szlenkIter 𝕜 ε K (n : Ordinal.{u})))

/-- Lancien's submultiplicativity for finite Szlenk derivations of the dual closed unit ball. -/
theorem szlenkIter_mul_eq_empty {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ε δ : ℝ} (hε : 0 < ε) {n m : ℕ}
    (hn : szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (n : Ordinal.{u}) = ∅)
    (hm : szlenkIter 𝕜 δ (weakStarClosedUnitBall 𝕜 X) (m : Ordinal.{u}) = ∅) :
    szlenkIter 𝕜 (ε * δ) (weakStarClosedUnitBall 𝕜 X) ((m * n : ℕ) : Ordinal.{u}) = ∅ :=
  Set.subset_empty_iff.mp <|
    (szlenkIter_mul_subset_szlenkIter hε hm (weakStarClosedUnitBall 𝕜 X) n).trans hn.subset

/-- If the Szlenk index of `X` is at most `ω₀`, there exists `M ≥ 2` such that for every `k : ℕ`,
the `M^(k+1)`-th `2^{-(k+1)}`-Szlenk derivation of the dual closed unit ball is empty. -/
theorem exists_pow_szlenkIter_eq_empty_of_szlenkIndex_le_omega {𝕜 : Type*} {X : Type u}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hSz : szlenkIndex 𝕜 X ≤ (Ordinal.omega0 : WithTop Ordinal.{u})) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ k : ℕ,
      szlenkIter 𝕜 ((1 / 2 : ℝ) ^ (k + 1)) (weakStarClosedUnitBall 𝕜 X)
        ((M ^ (k + 1) : ℕ) : Ordinal.{u}) = ∅ := by
  obtain ⟨M₀, hM₀⟩ :=
    exists_szlenkIter_nat_eq_empty_of_szlenkIndex_le_omega hSz (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max M₀ 2, le_max_right M₀ 2, ?_⟩
  have hM : szlenkIter 𝕜 (1 / 2 : ℝ) (weakStarClosedUnitBall 𝕜 X) ((max M₀ 2 : ℕ) : Ordinal.{u}) =
      ∅ := by
    refine Set.subset_empty_iff.mp ?_
    exact (szlenkIter_antitone_ord (Nat.cast_le.mpr (le_max_left M₀ 2))).trans hM₀.subset
  intro k
  induction k with
  | zero =>
    simpa using hM
  | succ k ih =>
    rw [pow_succ (1 / 2 : ℝ) (k + 1), pow_succ' (max M₀ 2) (k + 1)]
    exact szlenkIter_mul_eq_empty (by positivity) ih hM

/-- Finite Szlenk derivations of the weak$^*$ closed unit ball are symmetric under negation. -/
theorem neg_mem_szlenkIter_nat {𝕜 : Type*} {X : Type u} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ε : ℝ} (k : ℕ) {w : WeakDual 𝕜 X}
    (hw : w ∈ szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (k : Ordinal.{u})) :
    -w ∈ szlenkIter 𝕜 ε (weakStarClosedUnitBall 𝕜 X) (k : Ordinal.{u}) := by
  have he : ∀ u v : WeakDual 𝕜 X,
      ‖WeakDual.toStrongDual (Homeomorph.neg (WeakDual 𝕜 X) u) -
        WeakDual.toStrongDual (Homeomorph.neg (WeakDual 𝕜 X) v)‖ =
      1 * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖ := by
    intro u v
    change ‖WeakDual.toStrongDual (-u) - WeakDual.toStrongDual (-v)‖ =
      1 * ‖WeakDual.toStrongDual u - WeakDual.toStrongDual v‖
    rw [one_mul, map_neg, map_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
  have hB : Homeomorph.neg (WeakDual 𝕜 X) '' weakStarClosedUnitBall 𝕜 X =
      weakStarClosedUnitBall 𝕜 X := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      change -u ∈ weakStarClosedUnitBall 𝕜 X
      rw [mem_weakStarClosedUnitBall_iff, map_neg, norm_neg]
      exact mem_weakStarClosedUnitBall_iff.mp hu
    · intro hz
      refine ⟨-z, ?_, by simp⟩
      rw [mem_weakStarClosedUnitBall_iff, map_neg, norm_neg]
      exact mem_weakStarClosedUnitBall_iff.mp hz
  have hImg := image_homeomorph_szlenkIter_nat (Homeomorph.neg (WeakDual 𝕜 X)) zero_lt_one he
    ε (weakStarClosedUnitBall 𝕜 X) k
  rw [one_mul, hB] at hImg
  rw [← hImg]
  exact ⟨w, hw, rfl⟩

end PaperLib.NormedSpace

end

end
