module

public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import PaperLib.KnotTheory.Unknotting.NakanishiWendtLickorish.DoubleCoverBounds
public import PaperLib.LinearAlgebra.FiniteBilinearModule.BilinearWitt
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Bilinear

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.AddCircle
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.KnotTheory.Alexander
import TauCeti.KnotTheory.Markov.Conway
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
import TauCeti.LinearAlgebra.IntegralLattice.Examples
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import all TauCeti.KnotTheory.Markov.Basic

/-!
# Double Branched Cover Linking Form and Cyclicity of Cyclic Branched Covers

Isometry invariance and structural properties of the double branched cover discriminant lattice and
$m$-fold cyclic branched cover homology of a knot Seifert matrix under standard Lean axioms:

1. **Braid crossing connectedness and knot Seifert matrices**:
   `braidUnknottingNumber_ne_top_of_isBraidKnot`, `IsKnotSeifertMatrix`, `seifertDeterminant`,
   `knotDeterminant`, `RepresentsKnot`, `isKnotSeifertMatrix_of_representsKnot`,
   `IsKnotSeifertMatrix.odd_knotDeterminant`, and S-equivalence invariance.
2. **Cyclic branched cover homology and discriminant lattice**: `cyclicBranchedHomology`,
   `moduleMinGen_cyclicBranchedHomology_le`, `cyclicBranchedHomologyTwoLinearEquiv`,
   `doubleBranchedLattice`, `doubleBranchedBilinearModule`,
   `doubleBranchedBilinearModule_linearEquiv_cyclicBranchedHomologyTwo`,
   `ofGramMatrixCongrIsometry`, S-equivalence isometry invariance of
   `doubleBranchedBilinearModule`, `moduleMinGen_int_eq_minGenerators`, and `pRank_le_moduleMinGen`.
-/

public section

open scoped Matrix Polynomial
open Matrix LaurentPolynomial TauCeti TauCeti.KnotTheory TauCeti.IntegralLattice

namespace KnotTheory.Unknotting

/-! ### Section 1: Braid Crossing Connectedness and Knot Seifert Matrices -/

section KnotSeifert

open BraidGroup

private def crossingRel (n : ℕ) (x y : BraidGroup n) : Prop :=
  ∃ i : Fin (n - 1), x = sigma i ∧ y = (sigma i)⁻¹

private def crossingCon (n : ℕ) : Con (BraidGroup n) := _root_.conGen (crossingRel n)

private lemma crossingRel_permHom {n : ℕ} {x y : BraidGroup n} (h : crossingRel n x y) :
    permHom n x = permHom n y := by
  obtain ⟨i, rfl, rfl⟩ := h
  rw [map_inv, permHom_sigma, inv_eq_of_mul_eq_one_right (transposition_mul_self i)]

private def permHomCrossingQuot (n : ℕ) : (crossingCon n).Quotient →* Equiv.Perm (Fin n) :=
  (crossingCon n).lift (permHom n) (Con.conGen_le.mpr fun _ _ h ↦ crossingRel_permHom h)

private lemma permHomCrossingQuot_surjective (n : ℕ) :
    Function.Surjective (permHomCrossingQuot n) := fun π ↦
  let ⟨b, hb⟩ := permHom_surjective n π
  ⟨(crossingCon n).mk' b, hb⟩

private lemma qmk_sigma_eq_inv {n : ℕ} (i : Fin (n - 1)) :
    (crossingCon n).mk' (sigma i) = ((crossingCon n).mk' (sigma i))⁻¹ := by
  rw [← map_inv]; exact (Con.eq _).mpr (ConGen.Rel.of _ _ ⟨i, rfl, rfl⟩)

private lemma qmk_sigma_mul_self {n : ℕ} (i : Fin (n - 1)) :
    (crossingCon n).mk' (sigma i) * (crossingCon n).mk' (sigma i) = 1 := by
  calc (crossingCon n).mk' (sigma i) * (crossingCon n).mk' (sigma i)
      = (crossingCon n).mk' (sigma i) * ((crossingCon n).mk' (sigma i))⁻¹ := by
        rw [← qmk_sigma_eq_inv]
    _ = 1 := mul_inv_cancel _

private lemma qmk_sigma_zpow {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) :
    (crossingCon n).mk' (sigma i ^ (ε : ℤ)) = (crossingCon n).mk' (sigma i) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv]
    exact (qmk_sigma_eq_inv i).symm

private lemma reachable_of_crossingCon {n : ℕ} {b₁ b₂ : BraidGroup (n + 1)}
    (h : crossingCon (n + 1) b₁ b₂) :
    crossingGraph.Reachable (toBraidKnot ⟨n, b₁⟩) (toBraidKnot ⟨n, b₂⟩) := by
  have hgen : ∀ {x y : BraidGroup (n + 1)}, ConGen.Rel (crossingRel (n + 1)) x y →
      ∀ u v : BraidGroup (n + 1),
        crossingGraph.Reachable (toBraidKnot ⟨n, u * x * v⟩) (toBraidKnot ⟨n, u * y * v⟩) := by
    intro x y hxy
    induction hxy with
    | of _ _ hr =>
      intro u v; obtain ⟨i, rfl, rfl⟩ := hr
      exact reachable_crossingGraph_of_isCrossingMove (isCrossingMove_of_isCrossingStep
        (isCrossingStep_iff.mpr ⟨n, u, v, i, 1, by simp, by simp⟩))
    | refl _ => intro u v; exact SimpleGraph.Reachable.refl _
    | symm _ ih => intro u v; exact (ih u v).symm
    | trans _ _ ih₁ ih₂ => intro u v; exact (ih₁ u v).trans (ih₂ u v)
    | @mul x₁ x₂ y₁ y₂ _ _ ih₁ ih₂ =>
      intro u v
      have h1 := ih₁ u (y₁ * v)
      have h2 : crossingGraph.Reachable (toBraidKnot ⟨n, u * x₂ * (y₁ * v)⟩)
          (toBraidKnot ⟨n, u * x₂ * (y₂ * v)⟩) := by
        simpa only [mul_assoc] using ih₂ (u * x₂) v
      simpa only [mul_assoc] using h1.trans h2
  simpa only [one_mul, mul_one] using hgen h 1 1

private def qIncl (m : ℕ) : (crossingCon (m + 1)).Quotient →* (crossingCon (m + 2)).Quotient :=
  (crossingCon (m + 1)).lift ((crossingCon (m + 2)).mk'.comp strandIncl)
    (Con.conGen_le.mpr fun _ _ h ↦ by
      obtain ⟨i, rfl, rfl⟩ := h
      let j : Fin m := i
      rw [Con.ker_rel, MonoidHom.comp_apply, MonoidHom.comp_apply]
      change (crossingCon (m + 2)).mk' (strandIncl (sigma j)) =
        (crossingCon (m + 2)).mk' (strandIncl (sigma j)⁻¹)
      rw [map_inv, strandIncl_sigma (n := m) j]
      exact (Con.eq (crossingCon (m + 2))).mpr
        (ConGen.Rel.of _ _ ⟨j.castSucc, rfl, rfl⟩))

private lemma qIncl_mk (m : ℕ) (b : BraidGroup (m + 1)) :
    qIncl m ((crossingCon (m + 1)).mk' b) = (crossingCon (m + 2)).mk' (strandIncl b) := rfl

private def crossingTail (m : ℕ) : ℕ → (crossingCon (m + 2)).Quotient
  | 0 => 1
  | k + 1 =>
    if hk : k ≤ m then crossingTail m k * (crossingCon (m + 2)).mk' (sigma ⟨m - k, by omega⟩)
    else 1

private lemma crossingTail_comm_of_lt {m : ℕ} :
    ∀ k ≤ m + 1, ∀ j : Fin (m + 1), j.1 + 1 < m + 1 - k →
      crossingTail m k * (crossingCon (m + 2)).mk' (sigma j) =
        (crossingCon (m + 2)).mk' (sigma j) * crossingTail m k
  | 0, _, _, _ => by simp [crossingTail]
  | k + 1, hk, j, hj => by
    have hk' : k ≤ m := by omega
    simp only [crossingTail, hk', ↓reduceDIte]
    have hcomm : (crossingCon (m + 2)).mk' (sigma ⟨m - k, by omega⟩) *
        (crossingCon (m + 2)).mk' (sigma j) =
        (crossingCon (m + 2)).mk' (sigma j) *
          (crossingCon (m + 2)).mk' (sigma ⟨m - k, by omega⟩) := by
      rw [← map_mul, ← map_mul, sigma_mul_sigma_comm (Or.inr (by dsimp; omega))]
    rw [mul_assoc, hcomm, ← mul_assoc,
      crossingTail_comm_of_lt k (by omega) j (by omega), mul_assoc]

private lemma crossingTail_mul_s {m : ℕ} :
    ∀ k ≤ m + 1, ∀ j : Fin (m + 1),
      ∃ (a : (crossingCon (m + 1)).Quotient) (k' : ℕ), k' ≤ m + 1 ∧
        crossingTail m k * (crossingCon (m + 2)).mk' (sigma j) = qIncl m a * crossingTail m k' := by
  intro k hk j
  rcases lt_trichotomy (j.1 + 1) (m + 1 - k) with hj1 | hj2 | hj3
  · have hjm : j.1 < m := by omega
    refine ⟨(crossingCon (m + 1)).mk' (sigma ⟨j.1, hjm⟩), k, hk, ?_⟩
    rw [crossingTail_comm_of_lt k hk j hj1, qIncl_mk, strandIncl_sigma]
    rfl
  · have hk' : k ≤ m := by omega
    refine ⟨1, k + 1, by omega, ?_⟩
    have hj_eq : j = ⟨m - k, by omega⟩ := Fin.ext (by dsimp; omega)
    simp only [map_one, one_mul, crossingTail, hk', ↓reduceDIte, hj_eq]
  · rcases eq_or_lt_of_le (by omega : m + 1 - k ≤ j.1) with hj_eq | hj_gt
    · have hkpos : 1 ≤ k := by omega
      obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
      refine ⟨1, k₀, by omega, ?_⟩
      have hk₀ : k₀ ≤ m := by omega
      have hj_eq' : j = ⟨m - k₀, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [map_one, one_mul, crossingTail, hk₀, ↓reduceDIte, hj_eq', mul_assoc,
        qmk_sigma_mul_self, mul_one]
    · suffices h : ∀ k ≤ m + 1, m + 1 - k < j.1 →
          ∃ a : (crossingCon (m + 1)).Quotient,
            crossingTail m k * (crossingCon (m + 2)).mk' (sigma j) = qIncl m a * crossingTail m k
        from let ⟨a, ha⟩ := h k hk hj_gt; ⟨a, k, hk, ha⟩
      intro k' hk' hlt
      induction k' with
      | zero => omega
      | succ k₀ ih =>
        have hk₀ : k₀ ≤ m := by omega
        simp only [crossingTail, hk₀, ↓reduceDIte]
        rcases eq_or_lt_of_le (by omega : m - k₀ + 1 ≤ j.1) with hadj | hfar
        · have hk₀pos : 1 ≤ k₀ := by omega
          obtain ⟨k₁, rfl⟩ : ∃ k₁, k₀ = k₁ + 1 := ⟨k₀ - 1, by omega⟩
          let l : Fin (m + 1) := ⟨m - (k₁ + 1), by omega⟩
          have hlm : l.1 < m := by dsimp [l]; omega
          have hj_eq : j = ⟨m - k₁, by omega⟩ := Fin.ext (by dsimp; omega)
          refine ⟨(crossingCon (m + 1)).mk' (sigma ⟨l.1, hlm⟩), ?_⟩
          have hsig : sigma (n := m + 2) ⟨m - k₁, by omega⟩ = sigma (n := m + 2) j :=
            congrArg (sigma (n := m + 2)) hj_eq.symm
          have hk₁ : k₁ ≤ m := by omega
          have htail : crossingTail m (k₁ + 1) =
              crossingTail m k₁ * (crossingCon (m + 2)).mk' (sigma j) := by
            simp only [crossingTail, hk₁, ↓reduceDIte, hsig]
          have hbraid : (crossingCon (m + 2)).mk' (sigma j) *
              (crossingCon (m + 2)).mk' (sigma l) *
              (crossingCon (m + 2)).mk' (sigma j) =
              (crossingCon (m + 2)).mk' (sigma l) *
              (crossingCon (m + 2)).mk' (sigma j) *
              (crossingCon (m + 2)).mk' (sigma l) := by
            rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
              sigma_braid (Or.inr (by dsimp [l, hj_eq]; omega))]
          have hcomm := crossingTail_comm_of_lt k₁ (by omega) l (by dsimp [l]; omega)
          have hq : qIncl m ((crossingCon (m + 1)).mk' (sigma ⟨l.1, hlm⟩)) =
              (crossingCon (m + 2)).mk' (sigma l) := by
            rw [qIncl_mk, strandIncl_sigma]; rfl
          have hl' : (⟨m - (k₁ + 1), by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
          rw [hl', hq, htail, mul_assoc (crossingTail m k₁), mul_assoc (crossingTail m k₁), hbraid,
            ← mul_assoc (crossingTail m k₁), ← mul_assoc (crossingTail m k₁), hcomm]
          simp only [mul_assoc]
        · obtain ⟨a, ha⟩ := ih (by omega) (by omega)
          refine ⟨a, ?_⟩
          have hcomm : (crossingCon (m + 2)).mk' (sigma ⟨m - k₀, by omega⟩) *
              (crossingCon (m + 2)).mk' (sigma j) =
              (crossingCon (m + 2)).mk' (sigma j) *
                (crossingCon (m + 2)).mk' (sigma ⟨m - k₀, by omega⟩) := by
            rw [← map_mul, ← map_mul, sigma_mul_sigma_comm (Or.inl (by dsimp; omega))]
          rw [mul_assoc, hcomm, ← mul_assoc, ha, mul_assoc]

private lemma exists_surjective_fin_factorial :
    ∀ n : ℕ, ∃ f : Fin n.factorial → (crossingCon n).Quotient, Function.Surjective f
  | 0 => ⟨fun _ ↦ 1, fun q ↦ by
    obtain ⟨b, rfl⟩ := (crossingCon 0).mk'_surjective q
    exact ⟨⟨0, by decide⟩, by rw [eq_one_of_le_one (by omega) b, map_one]⟩⟩
  | 1 => ⟨fun _ ↦ 1, fun q ↦ by
    obtain ⟨b, rfl⟩ := (crossingCon 1).mk'_surjective q
    exact ⟨⟨0, by decide⟩, by rw [eq_one_of_le_one (by omega) b, map_one]⟩⟩
  | m + 2 => by
    obtain ⟨f, hf⟩ := exists_surjective_fin_factorial (m + 1)
    have hprod : ∀ (w : BraidWord (m + 2)) (a : (crossingCon (m + 1)).Quotient) (k : ℕ),
        k ≤ m + 1 → ∃ (a' : (crossingCon (m + 1)).Quotient) (k' : ℕ), k' ≤ m + 1 ∧
          (qIncl m a * crossingTail m k) * (crossingCon (m + 2)).mk' w.toBraid =
            qIncl m a' * crossingTail m k' := by
      intro w
      induction w with
      | nil =>
        intro a k hk
        refine ⟨a, k, hk, ?_⟩
        rw [BraidWord.toBraid_nil (n := m + 2), map_one, mul_one]
      | cons x w ih =>
        intro a k hk
        rw [BraidWord.toBraid_cons, map_mul, qmk_sigma_zpow]
        obtain ⟨b, k₁, hk₁, hb⟩ := crossingTail_mul_s k hk x.1
        rw [← mul_assoc, mul_assoc (qIncl m a), hb, ← mul_assoc, ← map_mul]
        exact ih (a * b) k₁ hk₁
    let g : Fin (m + 1).factorial × Fin (m + 2) → (crossingCon (m + 2)).Quotient :=
      fun p ↦ qIncl m (f p.1) * crossingTail m p.2.1
    have hg : Function.Surjective g := fun q ↦ by
      obtain ⟨b, rfl⟩ := (crossingCon (m + 2)).mk'_surjective q
      obtain ⟨w, rfl⟩ := BraidWord.toBraid_surjective b
      obtain ⟨a', k', hk', hwk⟩ := hprod w 1 0 (Nat.zero_le _)
      obtain ⟨i, rfl⟩ := hf a'
      refine ⟨(i, ⟨k', Nat.lt_succ_of_le hk'⟩), ?_⟩
      simpa [g, crossingTail] using hwk.symm
    let e : Fin (m + 2).factorial ≃ Fin (m + 1).factorial × Fin (m + 2) :=
      (finCongr (by rw [Nat.factorial_succ, mul_comm])).trans finProdFinEquiv.symm
    exact ⟨g ∘ e, hg.comp e.surjective⟩

private lemma crossingCon_of_permHom_eq {n : ℕ} {b₁ b₂ : BraidGroup n}
    (h : permHom n b₁ = permHom n b₂) : crossingCon n b₁ b₂ := by
  obtain ⟨f, hf⟩ := exists_surjective_fin_factorial n
  have : Finite (crossingCon n).Quotient := Finite.of_surjective f hf
  let _ := Fintype.ofFinite (crossingCon n).Quotient
  have hcard : Fintype.card (crossingCon n).Quotient = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact le_antisymm (by simpa using Fintype.card_le_of_surjective f hf)
      (by simpa [Fintype.card_perm, Fintype.card_fin] using
        Fintype.card_le_of_surjective (permHomCrossingQuot n) (permHomCrossingQuot_surjective n))
  exact (Con.eq _).mp ((Fintype.bijective_iff_surjective_and_card (permHomCrossingQuot n)).mpr
    ⟨permHomCrossingQuot_surjective n, hcard⟩ |>.1 h)

private lemma permHom_conj_swap_last {n : ℕ} (b : BraidGroup (n + 2))
    (hcomp : (⟨n + 1, b⟩ : MarkovBraid).componentCount = 1) :
    ∃ b_α b_ρ : BraidGroup (n + 1),
      MarkovEquiv ⟨n + 1, b⟩ ⟨n + 1, strandIncl b_α * b * (strandIncl b_α)⁻¹⟩ ∧
      permHom (n + 2) (strandIncl b_α * b * (strandIncl b_α)⁻¹) =
        permHom (n + 2) (sigma (Fin.last n) * strandIncl b_ρ) ∧
      (⟨n, b_ρ⟩ : MarkovBraid).componentCount = 1 := by
  let π := permHom (n + 2) b
  have hne : π (Fin.last (n + 1)) ≠ Fin.last (n + 1) := by
    intro hfix
    obtain ⟨k, hk⟩ := orbitCount_le_one_iff.mp (hcomp : orbitCount π = 1).le 0 (Fin.last (n + 1))
    have hinv : π⁻¹ (Fin.last (n + 1)) = Fin.last (n + 1) := π.symm_apply_eq.mpr hfix.symm
    have hzpow : ∀ m : ℤ, (π ^ m) (Fin.last (n + 1)) = Fin.last (n + 1) := fun m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred m ih => rw [_root_.zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
    have h0 : (0 : Fin (n + 2)) = Fin.last (n + 1) := by
      calc (0 : Fin (n + 2)) = (π ^ (-k) * π ^ k) 0 := by
            rw [← _root_.zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
        _ = (π ^ (-k)) ((π ^ k) 0) := Equiv.Perm.mul_apply _ _ _
        _ = Fin.last (n + 1) := by rw [hk, hzpow (-k)]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h0; omega
  obtain ⟨q, hq⟩ := Fin.eq_castSucc_of_ne_last hne
  obtain ⟨b_α, hb_α⟩ := permHom_surjective (n + 1) (Equiv.swap q (Fin.last n))
  let b' := strandIncl b_α * b * (strandIncl b_α)⁻¹
  have hmarkov : MarkovEquiv ⟨n + 1, b⟩ ⟨n + 1, b'⟩ :=
    (IsMarkovMove.conj b (strandIncl b_α)).markovEquiv.symm
  let π' := permHom (n + 2) b'
  have hτ_inv_last : (permHom (n + 2) (strandIncl b_α))⁻¹ (Fin.last (n + 1)) = Fin.last (n + 1) :=
    (permHom (n + 2) (strandIncl b_α)).symm_apply_eq.mpr (permHom_strandIncl_last b_α).symm
  have hπ'_last : π' (Fin.last (n + 1)) = (Fin.last n).castSucc := by
    dsimp only [π', b']
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ_inv_last]
    change permHom (n + 2) (strandIncl b_α) (π (Fin.last (n + 1))) = (Fin.last n).castSucc
    rw [← hq, permHom_strandIncl_castSucc, hb_α, Equiv.swap_apply_left]
  let s : Equiv.Perm (Fin (n + 2)) := permHom (n + 2) (sigma (Fin.last n))
  have hs_def : s = Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := permHom_sigma_last n
  let ρ' : Equiv.Perm (Fin (n + 2)) := s * π'
  have hρ'_last : ρ' (Fin.last (n + 1)) = Fin.last (n + 1) := by
    dsimp only [ρ']; rw [Equiv.Perm.mul_apply, hπ'_last, hs_def, Equiv.swap_apply_left]
  have hρ'_inv_last : ρ'⁻¹ (Fin.last (n + 1)) = Fin.last (n + 1) :=
    ρ'.symm_apply_eq.mpr hρ'_last.symm
  have hρ'_ne : ∀ i : Fin (n + 1), ρ' i.castSucc ≠ Fin.last (n + 1) := fun i hi ↦
    (Fin.castSucc_lt_last i).ne (ρ'.injective (hi.trans hρ'_last.symm))
  have hρ'_inv_ne : ∀ j : Fin (n + 1), ρ'⁻¹ j.castSucc ≠ Fin.last (n + 1) := fun j hj ↦
    (Fin.castSucc_lt_last j).ne (ρ'⁻¹.injective (hj.trans hρ'_inv_last.symm))
  let ρ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun i ↦ ⟨(ρ' i.castSucc).1, Fin.lt_last_iff_ne_last.mpr (hρ'_ne i)⟩
      invFun := fun j ↦ ⟨(ρ'⁻¹ j.castSucc).1, Fin.lt_last_iff_ne_last.mpr (hρ'_inv_ne j)⟩
      left_inv := fun i ↦ Fin.ext (by
        have hcast : (⟨(ρ' i.castSucc).1,
            Fin.lt_last_iff_ne_last.mpr (hρ'_ne i)⟩ : Fin (n + 1)).castSucc = ρ' i.castSucc :=
          Fin.ext rfl
        change (ρ'⁻¹ _).1 = i.1
        rw [hcast, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, Fin.val_castSucc])
      right_inv := fun j ↦ Fin.ext (by
        have hcast : (⟨(ρ'⁻¹ j.castSucc).1,
            Fin.lt_last_iff_ne_last.mpr (hρ'_inv_ne j)⟩ : Fin (n + 1)).castSucc =
            ρ'⁻¹ j.castSucc :=
          Fin.ext rfl
        change (ρ' _).1 = j.1
        rw [hcast, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          Fin.val_castSucc]) }
  obtain ⟨b_ρ, hb_ρ⟩ := permHom_surjective (n + 1) ρ
  have hperm_ρ : permHom (n + 2) (strandIncl b_ρ) = ρ' := by
    refine Equiv.Perm.ext fun x ↦ Fin.lastCases ?_ (fun i ↦ ?_) x
    · rw [permHom_strandIncl_last, hρ'_last]
    · rw [permHom_strandIncl_castSucc, hb_ρ]; exact Fin.ext rfl
  have hperm_eq : π' = permHom (n + 2) (sigma (Fin.last n) * strandIncl b_ρ) := by
    rw [map_mul, hperm_ρ]
    change π' = s * (s * π')
    rw [← mul_assoc, show s * s = 1 from by rw [hs_def, Equiv.swap_mul_self], one_mul]
  have hcomp_ρ : (⟨n, b_ρ⟩ : MarkovBraid).componentCount = 1 := by
    calc (⟨n, b_ρ⟩ : MarkovBraid).componentCount
        = (⟨n + 1, strandIncl b_ρ * sigma (Fin.last n)⟩ : MarkovBraid).componentCount :=
          (MarkovBraid.componentCount_stabilize b_ρ).symm
      _ = (⟨n + 1, sigma (Fin.last n) * (strandIncl b_ρ * sigma (Fin.last n)) *
            (sigma (Fin.last n))⁻¹⟩ : MarkovBraid).componentCount :=
          (MarkovBraid.componentCount_conj _ _).symm
      _ = (⟨n + 1, sigma (Fin.last n) * strandIncl b_ρ⟩ : MarkovBraid).componentCount := by
          simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = orbitCount (permHom (n + 2) (sigma (Fin.last n) * strandIncl b_ρ)) := rfl
      _ = orbitCount π' := by rw [← hperm_eq]
      _ = (⟨n + 1, b⟩ : MarkovBraid).componentCount := hmarkov.componentCount_eq.symm
      _ = 1 := hcomp
  exact ⟨b_α, b_ρ, hmarkov, hperm_eq, hcomp_ρ⟩

/-- Every knot class (`IsBraidKnot K`) has finite braid unknotting number (`≠ ⊤`). -/
theorem braidUnknottingNumber_ne_top_of_isBraidKnot {K : BraidKnotQuotient} (hK : IsBraidKnot K) :
    braidUnknottingNumber K ≠ ⊤ := by
  have hreach : ∀ n : ℕ, ∀ b : BraidGroup (n + 1),
      (⟨n, b⟩ : MarkovBraid).componentCount = 1 →
      crossingGraph.Reachable (toBraidKnot ⟨n, b⟩) unknotBraid := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b hb
      cases n with
      | zero => rw [eq_one_of_le_one (by omega) b, ← unknotBraid_def]
      | succ m =>
        obtain ⟨b_α, b_ρ, hmarkov, hperm, hbρ⟩ := permHom_conj_swap_last b hb
        have hc1 : crossingGraph.Reachable
            (toBraidKnot ⟨m + 1, strandIncl b_α * b * (strandIncl b_α)⁻¹⟩)
            (toBraidKnot ⟨m + 1, sigma (Fin.last m) * strandIncl b_ρ⟩) :=
          reachable_of_crossingCon (crossingCon_of_permHom_eq hperm)
        have hm1 : MarkovEquiv ⟨m + 1, sigma (Fin.last m) * strandIncl b_ρ⟩
            ⟨m + 1, strandIncl b_ρ * sigma (Fin.last m)⟩ := by
          have := (IsMarkovMove.conj (strandIncl b_ρ * sigma (Fin.last m))
            (sigma (Fin.last m))).markovEquiv
          simpa only [mul_assoc, mul_inv_cancel, mul_one] using this
        have hm2 : MarkovEquiv ⟨m + 1, strandIncl b_ρ * sigma (Fin.last m)⟩ ⟨m, b_ρ⟩ :=
          (IsMarkovMove.stabilize b_ρ).markovEquiv
        rw [toBraidKnot_eq_iff.mpr hmarkov]
        rw [toBraidKnot_eq_iff.mpr (hm1.trans hm2)] at hc1
        exact hc1.trans (ih m (Nat.lt_succ_self m) b_ρ hbρ)
  obtain ⟨⟨n, b⟩, rfl⟩ := toBraidKnot_surjective K
  rw [isBraidKnot_iff, braidComponentCount_toBraidKnot] at hK
  rw [braidUnknottingNumber_def]
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hreach n b hK)

/-- A square integer matrix `V` is a **knot Seifert matrix** when `V - Vᵀ` is unimodular. -/
def IsKnotSeifertMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) : Prop :=
  IsUnit (V - Vᵀ).det

/-- Characterization of `IsKnotSeifertMatrix`. -/
@[simp] theorem isKnotSeifertMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) : IsKnotSeifertMatrix V ↔ IsUnit (V - Vᵀ).det := by
  rw [IsKnotSeifertMatrix]

/-- Signed determinant `det (V + Vᵀ)` of a Seifert matrix `V`. -/
def seifertDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) : ℤ :=
  (V + Vᵀ).det

/-- Defining equation for `seifertDeterminant`. -/
theorem seifertDeterminant_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    seifertDeterminant V = (V + Vᵀ).det := by rw [seifertDeterminant]

/-- Unsigned **knot determinant** `|det (V + Vᵀ)|` of a Seifert matrix `V`. -/
def knotDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) : ℕ :=
  (V + Vᵀ).det.natAbs

/-- Defining equation for `knotDeterminant`. -/
theorem knotDeterminant_def {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    knotDeterminant V = (V + Vᵀ).det.natAbs := by rw [knotDeterminant]

/-- A matrix `V : Matrix ι ι ℤ` **represents** `K : BraidKnotQuotient` if it is S-equivalent to the
braid Seifert matrix of an all-level word representing `K`. -/
def RepresentsKnot (K : BraidKnotQuotient) {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) : Prop :=
  ∃ (n : ℕ) (w : BraidWord (n + 1)),
    toBraidKnot ⟨n, w.toBraid⟩ = K ∧ BraidUsesAllLevels w ∧
    IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w)
      ⟨Fintype.card ι, V.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm⟩

/-- Characterization of `RepresentsKnot`. -/
theorem representsKnot_iff {K : BraidKnotQuotient} {ι : Type*} [Fintype ι]
    (V : Matrix ι ι ℤ) : RepresentsKnot K V ↔
    ∃ (n : ℕ) (w : BraidWord (n + 1)),
      toBraidKnot ⟨n, w.toBraid⟩ = K ∧ BraidUsesAllLevels w ∧
      IntegralSquareMatrix.SEquivalent (braidIntegralSeifertMatrix w)
        ⟨Fintype.card ι, V.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm⟩ := by
  rw [RepresentsKnot]

/-- An all-level word `w` representing `K` has `w.seifertMatrix` representing `K`. -/
theorem representsKnot_of_toBraid_eq {n : ℕ} {w : BraidWord (n + 1)} {K : BraidKnotQuotient}
    (hK : toBraidKnot ⟨n, w.toBraid⟩ = K) (hu : BraidUsesAllLevels w) :
    RepresentsKnot K w.seifertMatrix :=
  ⟨n, w, hK, hu, IntegralSquareMatrix.SEquivalent.refl _⟩

/-- Any two Seifert matrices representing the same knot are S-equivalent. -/
theorem RepresentsKnot.sEquivalent {K : BraidKnotQuotient} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ} (hV : RepresentsKnot K V) (hW : RepresentsKnot K W) :
    IntegralSquareMatrix.SEquivalent
      ⟨Fintype.card ι, V.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm⟩
      ⟨Fintype.card κ, W.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin κ).symm⟩ := by
  obtain ⟨n, w, hwK, hwu, hwV⟩ := hV
  obtain ⟨m, w', hw'K, hw'u, hw'W⟩ := hW
  have hM : MarkovEquiv ⟨n, w.toBraid⟩ ⟨m, w'.toBraid⟩ :=
    toBraidKnot_eq_iff.mp (hwK.trans hw'K.symm)
  exact hwV.symm.trans ((markovEquiv_sEquivalent_braidIntegralSeifertMatrix hM hwu hw'u).trans hw'W)

/-- S-equivalent matrices preserve `IsKnotSeifertMatrix`. -/
theorem sEquivalent_isKnotSeifertMatrix_iff {V W : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.SEquivalent V W) :
    IsKnotSeifertMatrix V.2 ↔ IsKnotSeifertMatrix W.2 := by
  have halex := IntegralSquareMatrix.SEquivalent.alexander_eq h
  have hdet : (V.2 - V.2ᵀ).det = (W.2 - W.2ᵀ).det := by
    rw [← eval₂_one_alexander V.2, ← eval₂_one_alexander W.2, halex]
  simp only [isKnotSeifertMatrix_iff, hdet]

/-- S-equivalent matrices have equal `knotDeterminant`. -/
theorem sEquivalent_knotDeterminant_eq {V W : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.SEquivalent V W) :
    knotDeterminant V.2 = knotDeterminant W.2 := by
  have hev := congrArg (eval₂ (RingHom.id ℤ) (-1 : ℤˣ))
    (IntegralSquareMatrix.SEquivalent.alexander_eq h)
  rw [eval₂_alexander, eval₂_alexander] at hev
  have hneg : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
      ((-1 : ℤˣ) : ℤ) • M.map (RingHom.id ℤ) - (M.map (RingHom.id ℤ))ᵀ = -(M + Mᵀ) := fun _ M ↦ by
    ext i j; simp [sub_eq_add_neg]; ring
  rw [hneg _ V.2, hneg _ W.2, Matrix.det_neg, Matrix.det_neg] at hev
  have hnat := congrArg Int.natAbs hev
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Fintype.card_fin] at hnat
  have hunit : ∀ k : ℤ, (((-1 : ℤˣ) ^ k : ℤˣ).val).natAbs = 1 := fun k ↦ by
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h' | h' <;> rw [h'] <;> decide
  simpa [knotDeterminant_def, hunit] using hnat

private lemma isKnotSeifertMatrix_submatrix_iff {κ κ' : Type*} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (M : Matrix κ κ ℤ) (e : κ' ≃ κ) :
    IsKnotSeifertMatrix (M.submatrix e e) ↔ IsKnotSeifertMatrix M := by
  rw [isKnotSeifertMatrix_iff, isKnotSeifertMatrix_iff, Matrix.transpose_submatrix,
    show M.submatrix e e - Mᵀ.submatrix e e = (M - Mᵀ).submatrix e e from rfl,
    Matrix.det_submatrix_equiv_self]

/-- Every Seifert matrix of a knot `IsBraidKnot K` satisfies `IsKnotSeifertMatrix V`. -/
theorem isKnotSeifertMatrix_of_representsKnot {K : BraidKnotQuotient} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hK : IsBraidKnot K) (hV : RepresentsKnot K V) :
    IsKnotSeifertMatrix V := by
  have hstep : ∀ {A B : BraidKnotQuotient}, IsCrossingMove A B →
      ((∃ (ιA : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (VA : Matrix ιA ιA ℤ),
        RepresentsKnot A VA ∧ IsKnotSeifertMatrix VA) ↔
      (∃ (ιB : Type) (_ : Fintype ιB) (_ : DecidableEq ιB) (VB : Matrix ιB ιB ℤ),
        RepresentsKnot B VB ∧ IsKnotSeifertMatrix VB)) := by
    intro A B hab
    rw [isCrossingMove_iff] at hab
    obtain ⟨β, γ, hst, rfl, rfl⟩ := hab
    obtain ⟨n, w, w', e, s, v, hwA, hwB, hwu, hw'u, _, hdiff⟩ :=
      exists_flipSign_words_of_isCrossingStep hst
    have heq_sub : (w'.seifertMatrix.submatrix e e) - (w'.seifertMatrix.submatrix e e)ᵀ =
        w.seifertMatrix - w.seifertMatrixᵀ := by
      have hsym : (s • Matrix.vecMulVec v v)ᵀ = s • Matrix.vecMulVec v v := by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          mul_comm]
      have h' : w'.seifertMatrix.submatrix e e = s • Matrix.vecMulVec v v + w.seifertMatrix :=
        sub_eq_iff_eq_add.mp hdiff
      rw [h', Matrix.transpose_add, hsym]; abel
    have hknot_iff : IsKnotSeifertMatrix w.seifertMatrix ↔
        IsKnotSeifertMatrix w'.seifertMatrix := by
      rw [← isKnotSeifertMatrix_submatrix_iff w'.seifertMatrix e, isKnotSeifertMatrix_iff,
        isKnotSeifertMatrix_iff, heq_sub]
    constructor
    · rintro ⟨ιA, _, _, VA, hVA, hVA_k⟩
      refine ⟨w'.seifertLoops, inferInstance, inferInstance, w'.seifertMatrix,
        representsKnot_of_toBraid_eq hwB hw'u, hknot_iff.mp ?_⟩
      have hs := hVA.sEquivalent (representsKnot_of_toBraid_eq hwA hwu)
      exact (isKnotSeifertMatrix_submatrix_iff w.seifertMatrix _).mp
        ((sEquivalent_isKnotSeifertMatrix_iff hs).mp
          ((isKnotSeifertMatrix_submatrix_iff VA _).mpr hVA_k))
    · rintro ⟨ιB, _, _, VB, hVB, hVB_k⟩
      refine ⟨w.seifertLoops, inferInstance, inferInstance, w.seifertMatrix,
        representsKnot_of_toBraid_eq hwA hwu, hknot_iff.mpr ?_⟩
      have hs := hVB.sEquivalent (representsKnot_of_toBraid_eq hwB hw'u)
      exact (isKnotSeifertMatrix_submatrix_iff w'.seifertMatrix _).mp
        ((sEquivalent_isKnotSeifertMatrix_iff hs).mp
          ((isKnotSeifertMatrix_submatrix_iff VB _).mpr hVB_k))
  have hunknot : ∃ (ιU : Type) (_ : Fintype ιU) (_ : DecidableEq ιU) (VU : Matrix ιU ιU ℤ),
      RepresentsKnot unknotBraid VU ∧ IsKnotSeifertMatrix VU := by
    let w0 : BraidWord 1 := []
    refine ⟨w0.seifertLoops, inferInstance, inferInstance, w0.seifertMatrix, ?_, ?_⟩
    · refine representsKnot_of_toBraid_eq ?_
        ((braidUsesAllLevels_iff w0).mpr (fun i ↦ Fin.elim0 i))
      rw [unknotBraid_def, show w0.toBraid = 1 from BraidWord.toBraid_nil]
    · rw [isKnotSeifertMatrix_iff, Matrix.det_isEmpty]; exact isUnit_one
  have hne_top := braidUnknottingNumber_ne_top_of_isBraidKnot hK
  rw [braidUnknottingNumber_def] at hne_top
  have hreach := SimpleGraph.edist_ne_top_iff_reachable.mp hne_top
  have hK_ex : ∃ (ιK : Type) (_ : Fintype ιK) (_ : DecidableEq ιK) (VK : Matrix ιK ιK ℤ),
      RepresentsKnot K VK ∧ IsKnotSeifertMatrix VK := by
    clear hK hV hne_top
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact hunknot
    | head hadj _ ih => exact (hstep (crossingGraph_adj.mp hadj).2).mpr ih
  obtain ⟨ιK, _, _, VK, hVK, hVK_k⟩ := hK_ex
  have hs := hVK.sEquivalent hV
  exact (isKnotSeifertMatrix_submatrix_iff V _).mp
    ((sEquivalent_isKnotSeifertMatrix_iff hs).mp
      ((isKnotSeifertMatrix_submatrix_iff VK _).mpr hVK_k))

/-- Every knot Seifert matrix has even size `Fintype.card ι`. -/
theorem IsKnotSeifertMatrix.even_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) : Even (Fintype.card ι) := by
  by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
  have hskew : (V - Vᵀ)ᵀ = -(V - Vᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose]; abel
  have hdet : (V - Vᵀ).det = -((V - Vᵀ).det) := by
    calc (V - Vᵀ).det = (V - Vᵀ)ᵀ.det := (Matrix.det_transpose _).symm
      _ = (-(V - Vᵀ)).det := by rw [hskew]
      _ = (-1 : ℤ) ^ Fintype.card ι * (V - Vᵀ).det := Matrix.det_neg _
      _ = -((V - Vᵀ).det) := by rw [hodd.neg_one_pow, neg_one_mul]
  have hzero : (V - Vᵀ).det = 0 := by omega
  rw [isKnotSeifertMatrix_iff, hzero] at hV; exact not_isUnit_zero hV

/-- Every knot Seifert matrix has odd `knotDeterminant V`. -/
theorem IsKnotSeifertMatrix.odd_knotDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) : Odd (knotDeterminant V) := by
  obtain ⟨k, hk⟩ := hV.even_card; rw [← two_mul] at hk
  have h4 := Matrix.four_dvd_neg_one_pow_mul_det_add_transpose_sub_det_sub_transpose hk V
  have hunit : (V - Vᵀ).det = 1 ∨ (V - Vᵀ).det = -1 := Int.isUnit_iff.mp hV
  have hodd_det : Odd (V + Vᵀ).det := by
    obtain ⟨c, hc⟩ := h4
    have hmul_odd : Odd ((-1 : ℤ) ^ k * (V + Vᵀ).det) := by
      rcases hunit with h1 | h1 <;> rw [h1] at hc
      · exact ⟨2 * c, by omega⟩
      · exact ⟨2 * c - 1, by omega⟩
    exact (Int.odd_mul.mp hmul_odd).2
  rw [knotDeterminant_def, Int.natAbs_odd]; exact hodd_det

/-- Every knot Seifert matrix has nonzero `det (V + Vᵀ)`. -/
theorem IsKnotSeifertMatrix.det_add_transpose_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) : (V + Vᵀ).det ≠ 0 := fun h ↦ by
  have hodd := hV.odd_knotDeterminant
  rw [knotDeterminant_def, h, Int.natAbs_zero] at hodd; exact Nat.not_odd_zero hodd

end KnotSeifert

/-! ### Section 2: Cyclic Branched Cover Homology, Discriminant Lattice, and p-Rank -/

section CyclicBranchedCover

/-- The first homology $H_1(\Sigma_m(K); \mathbb{Z}) \cong M_V / (t^m - 1) M_V$ of the
$m$-fold cyclic branched cover associated with a Seifert matrix `V`. -/
abbrev cyclicBranchedHomology {ι : Type*} [Fintype ι] (m : ℕ) (V : Matrix ι ι ℤ) : Type _ :=
  SeifertAlexanderModule V ⧸
    LinearMap.range ((T (m : ℤ) - (1 : ℤ[T;T⁻¹])) •
      (LinearMap.id : SeifertAlexanderModule V →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule V))

private lemma c_smul_eq_zsmul {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (c : ℤ) (x : M) :
    (C c : ℤ[T;T⁻¹]) • x = c • x := by
  rw [show (C c : ℤ[T;T⁻¹]) = ((c : ℤ) : ℤ[T;T⁻¹]) from map_intCast C c,
    Int.cast_smul_eq_zsmul]

/-- For a knot Seifert matrix `V`, multiplication by `T 1 - 1` on `SeifertAlexanderModule V`
is surjective. -/
theorem surjective_T_one_sub_one_of_isKnotSeifertMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) :
    Function.Surjective fun x : SeifertAlexanderModule V ↦
      (T (1 : ℤ) - (1 : ℤ[T;T⁻¹])) • x := by
  let K := LinearMap.range (alexanderMatrix V).mulVecLin
  let f : SeifertAlexanderModule V →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule V :=
    (T (1 : ℤ) - (1 : ℤ[T;T⁻¹])) • LinearMap.id
  have hconst : ∀ v : ι → ℤ, K.mkQ (fun i ↦ C (v i)) ∈ LinearMap.range f := fun v ↦ by
    let w : ι → ℤ := (V - Vᵀ)⁻¹ *ᵥ v
    have hw : (V - Vᵀ) *ᵥ w = v := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec]
    refine ⟨K.mkQ (fun i ↦ -C ((V *ᵥ w) i)), ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-(fun j ↦ C (w j)), funext fun i ↦ ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Pi.neg_apply, alexanderMatrix_apply, map_neg, mul_neg]
    have hwi : ∑ j, (V i j - V j i) * w j = v i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hw i
    rw [← hwi]; simp only [map_sum, map_mul, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, map_neg]; ring
  have hsingle : ∀ (j : ι) (p : ℤ[T;T⁻¹]), K.mkQ (Pi.single j p) ∈ LinearMap.range f := fun j p ↦ by
    refine LaurentPolynomial.induction_on p (fun a ↦ ?_) (fun {p₁ p₂} hp₁ hp₂ ↦ ?_)
      (fun n a hn ↦ ?_) (fun n a hn ↦ ?_)
    · convert hconst (Pi.single j a) using 2; ext i; by_cases hi : i = j <;> simp [hi]
    · rw [Pi.single_add, map_add]; exact add_mem hp₁ hp₂
    · have hmul : Pi.single j (C a * T ((n : ℤ) + 1)) =
          (T (1 : ℤ) - (1 : ℤ[T;T⁻¹])) • Pi.single j (C a * T (n : ℤ)) +
            Pi.single j (C a * T (n : ℤ)) := by
        funext i; by_cases hi : i = j
        · simp only [hi, Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [T_add]; ring
        · simp [hi]
      rw [hmul, map_add, map_smul]; exact add_mem (Submodule.smul_mem _ _ hn) hn
    · have hT1 : (T (-1 : ℤ) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; norm_num
      have hmul : Pi.single j (C a * T (-(n : ℤ) - 1)) =
          (-(T (-1 : ℤ)) * (T (1 : ℤ) - (1 : ℤ[T;T⁻¹]))) • Pi.single j (C a * T (-(n : ℤ))) +
            Pi.single j (C a * T (-(n : ℤ))) := by
        funext i; by_cases hi : i = j
        · simp only [hi, Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [show (-(T (-1 : ℤ)) * (T (1 : ℤ) - (1 : ℤ[T;T⁻¹]))) * (C a * T (-(n : ℤ))) +
              C a * T (-(n : ℤ)) =
              (-(T (-1 : ℤ) * T (1 : ℤ)) + T (-1 : ℤ) + 1) * (C a * T (-(n : ℤ))) by ring,
            hT1, add_right_comm (-1 : ℤ[T;T⁻¹]) (T (-1 : ℤ)) 1, neg_add_cancel, zero_add,
            show -(n : ℤ) - 1 = -(n : ℤ) + (-1 : ℤ) by ring, T_add]; ring
        · simp [hi]
      rw [hmul, map_add, map_smul]; exact add_mem (Submodule.smul_mem _ _ hn) hn
  change Function.Surjective f
  rw [← LinearMap.range_eq_top, eq_top_iff]; intro x _
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K x
  have hu : u = ∑ j : ι, Pi.single j (u j) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hu, map_sum]; exact sum_mem fun j _ ↦ hsingle j (u j)

private lemma polySum_mul_T_one_sub_one (m : ℕ) :
    (∑ r ∈ Finset.range m, (T (r : ℤ) : ℤ[T;T⁻¹])) * (T 1 - 1) = T (m : ℤ) - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, Nat.cast_succ, T_add]; ring

private lemma range_T_nat_sub_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) (m : ℕ) :
    LinearMap.range ((T (m : ℤ) - (1 : ℤ[T;T⁻¹])) •
      (LinearMap.id : SeifertAlexanderModule V →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule V)) =
    LinearMap.range ((∑ r ∈ Finset.range m, (T (r : ℤ) : ℤ[T;T⁻¹])) •
      (LinearMap.id : SeifertAlexanderModule V →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule V)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; refine ⟨(T (1 : ℤ) - (1 : ℤ[T;T⁻¹])) • x, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, polySum_mul_T_one_sub_one]
  · rintro _ ⟨x, rfl⟩; obtain ⟨y, hy⟩ := surjective_T_one_sub_one_of_isKnotSeifertMatrix hV x
    refine ⟨y, ?_⟩; simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [← hy, smul_smul, polySum_mul_T_one_sub_one]

/-- For a knot Seifert matrix `V` and `m > 0`, `cyclicBranchedHomology m V` is finitely generated
over `ℤ` by at most `(m - 1) * seifertNakanishiIndex V` elements. -/
theorem moduleMinGen_cyclicBranchedHomology_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) {m : ℕ} (hm : 0 < m) :
    Module.Finite ℤ (cyclicBranchedHomology m V) ∧
      moduleMinGen ℤ (cyclicBranchedHomology m V) ≤ (m - 1) * seifertNakanishiIndex V := by
  let M := SeifertAlexanderModule V
  let J := LinearMap.range ((T (m : ℤ) - (1 : ℤ[T;T⁻¹])) • (LinearMap.id : M →ₗ[ℤ[T;T⁻¹]] M))
  let Q := cyclicBranchedHomology m V
  let k := moduleMinGen ℤ[T;T⁻¹] M
  obtain ⟨s, hs⟩ := exists_span_eq_top_of_moduleMinGen ℤ[T;T⁻¹] M
  let s' : Fin (m - 1) × Fin k → Q := fun p ↦ (T (p.1.1 : ℤ) : ℤ[T;T⁻¹]) • J.mkQ (s p.2)
  let S : Submodule ℤ Q := Submodule.span ℤ (Set.range s')
  have hTm : ∀ q : Q, (T (m : ℤ) : ℤ[T;T⁻¹]) • q = q := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J q
    have h0 : (T (m : ℤ) - (1 : ℤ[T;T⁻¹])) • J.mkQ x = 0 := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
    rwa [sub_smul, one_smul, sub_eq_zero] at h0
  have hT_neg_m : ∀ q : Q, (T (-(m : ℤ)) : ℤ[T;T⁻¹]) • q = q := fun q ↦ by
    calc (T (-(m : ℤ)) : ℤ[T;T⁻¹]) • q
        = (T (-(m : ℤ)) : ℤ[T;T⁻¹]) • ((T (m : ℤ) : ℤ[T;T⁻¹]) • q) := by rw [hTm]
      _ = ((T (-(m : ℤ)) : ℤ[T;T⁻¹]) * T (m : ℤ)) • q := by rw [smul_smul]
      _ = q := by rw [← T_add, neg_add_cancel, T_zero, one_smul]
  have hT_mul : ∀ (d : ℤ) (q : Q), (T ((m : ℤ) * d) : ℤ[T;T⁻¹]) • q = q := fun d q ↦ by
    induction d using Int.induction_on with
    | zero => simp
    | succ d ih => rw [mul_add, mul_one, T_add, mul_smul, hTm, ih]
    | pred d ih =>
      rw [show (m : ℤ) * (-(d : ℤ) - 1) = (-(m : ℤ)) + (m : ℤ) * (-d) by ring, T_add, mul_smul,
        hT_neg_m, ih]
  have hP_kill : ∀ q : Q, (∑ r ∈ Finset.range m, (T (r : ℤ) : ℤ[T;T⁻¹])) • q = 0 := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J q
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (∑ r ∈ Finset.range m, (T (r : ℤ) : ℤ[T;T⁻¹])) • x ∈
      LinearMap.range ((T (m : ℤ) - (1 : ℤ[T;T⁻¹])) •
        (LinearMap.id : SeifertAlexanderModule V →ₗ[ℤ[T;T⁻¹]] SeifertAlexanderModule V))
    rw [range_T_nat_sub_one_eq hV m]; exact ⟨x, rfl⟩
  have hgen_T : ∀ (i : Fin k) (j : ℤ), (T j : ℤ[T;T⁻¹]) • J.mkQ (s i) ∈ S := fun i j ↦ by
    have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
    let r : ℕ := (j % (m : ℤ)).toNat
    have hr_lt : r < m := by have := Int.emod_lt_of_pos j hm_pos; omega
    have hr_eq : (r : ℤ) = j % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j hm_pos.ne')
    have hshift : (T j : ℤ[T;T⁻¹]) • J.mkQ (s i) = (T (r : ℤ) : ℤ[T;T⁻¹]) • J.mkQ (s i) := by
      have hj : j = (m : ℤ) * (j / (m : ℤ)) + (r : ℤ) := by rw [hr_eq, Int.mul_ediv_add_emod]
      conv_lhs => rw [hj, T_add, mul_comm, mul_smul, hT_mul]
    rw [hshift]
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hr_lt) with hlt | heq
    · exact Submodule.subset_span ⟨(⟨r, hlt⟩, i), rfl⟩
    · rw [Nat.pred_eq_sub_one] at heq; rw [heq]
      have hkill := hP_kill (J.mkQ (s i))
      have hm1 : (∑ r ∈ Finset.range m, (T (r : ℤ) : ℤ[T;T⁻¹])) =
          (∑ r ∈ Finset.range (m - 1), (T (r : ℤ) : ℤ[T;T⁻¹])) + T ((m - 1 : ℕ) : ℤ) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      rw [hm1, add_smul, Finset.sum_smul, add_eq_zero_iff_eq_neg] at hkill
      rw [neg_eq_iff_eq_neg.mp hkill.symm]; exact neg_mem (sum_mem fun u hu ↦
        Submodule.subset_span ⟨(⟨u, Finset.mem_range.mp hu⟩, i), rfl⟩)
  have hspan : S = ⊤ := by
    refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J q
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ[T;T⁻¹]).mp
      (hs ▸ Submodule.mem_top : x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range s))
    rw [← hc, Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum]
    refine sum_mem fun i _ ↦ ?_; rw [map_smul]
    refine LaurentPolynomial.induction_on (c i) (fun a ↦ ?_)
      (fun {p₁ p₂} hp₁ hp₂ ↦ ?_) (fun n a _ ↦ ?_) (fun n a _ ↦ ?_)
    · rw [c_smul_eq_zsmul]; exact Submodule.smul_mem _ _ (by simpa using hgen_T i 0)
    · rw [add_smul]; exact add_mem hp₁ hp₂
    · rw [mul_smul, c_smul_eq_zsmul]; exact Submodule.smul_mem _ _ (hgen_T i _)
    · rw [mul_smul, c_smul_eq_zsmul]; exact Submodule.smul_mem _ _ (hgen_T i _)
  let e : Fin ((m - 1) * k) ≃ Fin (m - 1) × Fin k := finProdFinEquiv.symm
  have hspan' : Submodule.span ℤ (Set.range (s' ∘ e)) = ⊤ := by
    rwa [Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hfin : Module.Finite ℤ Q := Module.Finite.of_surjective _
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination (R := ℤ) (v := s' ∘ e)).mp hspan')
  rw [seifertNakanishiIndex_def]; exact ⟨hfin, moduleMinGen_le_of_span_eq_top (s' ∘ e) hspan'⟩

/-- **Double branched cover homology isomorphism**: for any knot Seifert matrix `V`,
`cyclicBranchedHomology 2 V ≃ₗ[ℤ] (ι → ℤ) ⧸ range (V + Vᵀ)`. -/
noncomputable def cyclicBranchedHomologyTwoLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : IsKnotSeifertMatrix V) :
    cyclicBranchedHomology 2 V ≃ₗ[ℤ] ((ι → ℤ) ⧸ LinearMap.range (V + Vᵀ).mulVecLin) := by
  let M := SeifertAlexanderModule V
  let K := LinearMap.range (alexanderMatrix V).mulVecLin
  let J := LinearMap.range ((T (2 : ℤ) - (1 : ℤ[T;T⁻¹])) • (LinearMap.id : M →ₗ[ℤ[T;T⁻¹]] M))
  let L₂ := LinearMap.range (V + Vᵀ).mulVecLin
  let ev : ℤ[T;T⁻¹] →+* ℤ := eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
  have hev_C : ∀ c : ℤ, ev (C c) = c := fun c ↦ by simp [ev]
  have hev_T : ∀ k : ℤ, ev (T k) = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) := fun k ↦ by simp [ev]
  have hev_T2 : ev (T 2 - 1) = 0 := by simp [ev]
  have hmod_T1 : ∀ p : ℤ[T;T⁻¹], p - C (ev p) ∈ Ideal.span {(T 1 + 1 : ℤ[T;T⁻¹])} := fun p ↦ by
    refine LaurentPolynomial.induction_on p (fun a ↦ ?_) (fun {p₁ p₂} hp₁ hp₂ ↦ ?_)
      (fun n a _ ↦ ?_) (fun n a _ ↦ ?_)
    · rw [hev_C, sub_self]; exact zero_mem _
    · rw [map_add, map_add, show p₁ + p₂ - (C (ev p₁) + C (ev p₂)) =
        (p₁ - C (ev p₁)) + (p₂ - C (ev p₂)) by ring]; exact Ideal.add_mem _ hp₁ hp₂
    · have hpow : ∀ r : ℕ, ∃ q : ℤ[T;T⁻¹], T (r : ℤ) - C ((-1 : ℤ) ^ r) = q * (T 1 + 1) := by
        intro r; induction r with
        | zero => exact ⟨0, by simp⟩
        | succ r ih =>
          obtain ⟨q, hq⟩ := ih; refine ⟨T (r : ℤ) - q, ?_⟩
          rw [Nat.cast_succ, T_add, pow_succ, mul_neg_one, map_neg]; linear_combination -hq
      obtain ⟨q, hq⟩ := hpow (n + 1)
      have hev' : ev (C a * T ((n : ℤ) + 1)) = a * (-1 : ℤ) ^ (n + 1) := by
        rw [map_mul, hev_C, hev_T, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast,
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; simp
      rw [hev', show C a * T ((n : ℤ) + 1) - C (a * (-1 : ℤ) ^ (n + 1)) =
        C a * (T ((n + 1 : ℕ) : ℤ) - C ((-1 : ℤ) ^ (n + 1))) by
          simp only [Nat.cast_add, Nat.cast_one, map_mul, map_pow, map_neg, map_one]; ring,
        hq, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · have hpow : ∀ r : ℕ, ∃ q : ℤ[T;T⁻¹],
          T (-(r : ℤ)) - C ((-1 : ℤ) ^ r) = q * (T 1 + 1) := by
        intro r; induction r with
        | zero => exact ⟨0, by simp⟩
        | succ r ih =>
          obtain ⟨q, hq⟩ := ih; refine ⟨T (-((r + 1 : ℕ) : ℤ)) - q, ?_⟩
          have hT1 : (T (-((r + 1 : ℕ) : ℤ)) : ℤ[T;T⁻¹]) * T 1 = T (-(r : ℤ)) := by
            rw [← T_add]; congr 1; omega
          calc T (-((r + 1 : ℕ) : ℤ)) - C ((-1 : ℤ) ^ (r + 1))
              = T (-((r + 1 : ℕ) : ℤ)) * (T 1 + 1) - (T (-(r : ℤ)) - C ((-1 : ℤ) ^ r)) := by
                rw [mul_add, mul_one, hT1, pow_succ, mul_neg_one, map_neg]; ring
            _ = (T (-((r + 1 : ℕ) : ℤ)) - q) * (T 1 + 1) := by rw [hq]; ring
      obtain ⟨q, hq⟩ := hpow (n + 1)
      have hev' : ev (C a * T (-(n : ℤ) - 1)) = a * (-1 : ℤ) ^ (n + 1) := by
        rw [map_mul, hev_C, hev_T, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega,
          _root_.zpow_neg, zpow_natCast, show ((-1 : ℤˣ) ^ (n + 1))⁻¹ = (-1 : ℤˣ) ^ (n + 1) from by
            rw [← inv_pow, show (-1 : ℤˣ)⁻¹ = -1 by decide],
          Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      rw [hev', show C a * T (-(n : ℤ) - 1) - C (a * (-1 : ℤ) ^ (n + 1)) =
        C a * (T (-((n + 1 : ℕ) : ℤ)) - C ((-1 : ℤ) ^ (n + 1))) by
          simp only [map_mul, map_pow, map_neg, map_one, Nat.cast_add, Nat.cast_one]
          rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by omega]; ring, hq, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  let evVec : (ι → ℤ[T;T⁻¹]) →ₗ[ℤ] (ι → ℤ) :=
    { toFun := fun u i ↦ ev (u i)
      map_add' := fun u v ↦ funext fun i ↦ map_add ev (u i) (v i)
      map_smul' := fun r u ↦ funext fun i ↦ by simp [zsmul_eq_mul] }
  have hK_le : K.restrictScalars ℤ ≤ LinearMap.ker (L₂.mkQ.comp evVec) := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨-(evVec u), funext fun i ↦ ?_⟩
    simp only [evVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
      Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply,
      alexanderMatrix_apply, map_sum, map_sub, map_mul, hev_C, hev_T]
    exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  let fwdM : M →ₗ[ℤ] ((ι → ℤ) ⧸ L₂) := (K.restrictScalars ℤ).liftQ (L₂.mkQ.comp evVec) hK_le
  have hJ_le : J.restrictScalars ℤ ≤ LinearMap.ker fwdM := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K x
    rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, ← map_smul]
    change fwdM (Submodule.Quotient.mk ((T (2 : ℤ) - (1 : ℤ[T;T⁻¹])) • u)) = 0
    rw [show fwdM (Submodule.Quotient.mk ((T (2 : ℤ) - (1 : ℤ[T;T⁻¹])) • u)) =
      L₂.mkQ (evVec ((T (2 : ℤ) - (1 : ℤ[T;T⁻¹])) • u)) from Submodule.liftQ_apply _ _ _]
    rw [show evVec ((T (2 : ℤ) - (1 : ℤ[T;T⁻¹])) • u) = 0 from funext fun i ↦ by
      simp [evVec, hev_T2], map_zero]
  let fwd : cyclicBranchedHomology 2 V →ₗ[ℤ] ((ι → ℤ) ⧸ L₂) :=
    (J.restrictScalars ℤ).liftQ fwdM hJ_le
  have hJ_eq_T1 : J = LinearMap.range ((T (1 : ℤ) + 1 : ℤ[T;T⁻¹]) •
      (LinearMap.id : M →ₗ[ℤ[T;T⁻¹]] M)) := by
    have h := range_T_nat_sub_one_eq hV 2
    have hsum : (∑ r ∈ Finset.range 2, (T (r : ℤ) : ℤ[T;T⁻¹])) = T 1 + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [add_comm]
    rwa [hsum] at h
  have hT1_kill : ∀ x : M, J.mkQ ((T (1 : ℤ) + 1 : ℤ[T;T⁻¹]) • x) = 0 := fun x ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change _ ∈ J; rw [hJ_eq_T1]; exact ⟨x, rfl⟩
  let injVec : (ι → ℤ) →ₗ[ℤ] (ι → ℤ[T;T⁻¹]) :=
    { toFun := fun v i ↦ C (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add C (u i) (v i)
      map_smul' := fun r v ↦ funext fun i ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, zsmul_eq_mul, map_mul, map_intCast] }
  let injC : (ι → ℤ) →ₗ[ℤ] cyclicBranchedHomology 2 V :=
    (J.mkQ.restrictScalars ℤ).comp ((K.mkQ.restrictScalars ℤ).comp injVec)
  have hL₂_le : L₂ ≤ LinearMap.ker injC := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have hvec : (fun i ↦ C (((V + Vᵀ) *ᵥ w) i)) =
        (T 1 + 1 : ℤ[T;T⁻¹]) • (fun i ↦ C ((V *ᵥ w) i)) -
          (alexanderMatrix V) *ᵥ (fun j ↦ C (w j)) := by
      funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.add_apply, Matrix.transpose_apply, alexanderMatrix_apply, map_sum, map_mul, map_add,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    change J.mkQ (K.mkQ (fun i ↦ C (((V + Vᵀ) *ᵥ w) i))) = 0
    rw [hvec, map_sub, map_sub, show K.mkQ (alexanderMatrix V *ᵥ fun j ↦ C (w j)) = 0 from
      (Submodule.Quotient.mk_eq_zero K).mpr ⟨_, rfl⟩, map_zero, sub_zero, map_smul]
    exact hT1_kill _
  let bwd : ((ι → ℤ) ⧸ L₂) →ₗ[ℤ] cyclicBranchedHomology 2 V := L₂.liftQ injC hL₂_le
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun q ↦ ?_) (LinearMap.ext fun q ↦ ?_)
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective L₂ q
    change fwd (bwd (L₂.mkQ v)) = L₂.mkQ v
    rw [show bwd (L₂.mkQ v) = J.mkQ (K.mkQ (injVec v)) from Submodule.liftQ_apply _ _ _,
      show fwd (J.mkQ (K.mkQ (injVec v))) =
        fwdM (K.mkQ (injVec v)) from Submodule.liftQ_apply _ _ _,
      show fwdM (K.mkQ (injVec v)) = L₂.mkQ (evVec (injVec v)) from Submodule.liftQ_apply _ _ _,
      show evVec (injVec v) = v from funext fun i ↦ hev_C (v i)]
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J q
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K x
    change J.mkQ (K.mkQ (fun i ↦ C (ev (u i)))) = J.mkQ (K.mkQ u)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have hdiff : ∀ i, ∃ q : ℤ[T;T⁻¹], C (ev (u i)) - u i = (T 1 + 1) * q := fun i ↦ by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hmod_T1 (u i))
      exact ⟨-q, by rw [← neg_sub (u i) (C (ev (u i))), hq]; ring⟩
    choose q hq using hdiff
    have hvec : (fun i ↦ C (ev (u i))) - u = (T (1 : ℤ) + 1 : ℤ[T;T⁻¹]) • q := funext hq
    rw [hvec, map_smul]; exact hT1_kill (K.mkQ q)

/-- Integral lattice `(ℤ^ι, V + Vᵀ)` representing the double branched cover linking lattice. -/
noncomputable abbrev doubleBranchedLattice {ι : Type*} [Fintype ι] (V : Matrix ι ι ℤ) :
    IntegralLattice (ι → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ ι) (V + Vᵀ) (Matrix.isSymm_add_transpose_self V)

/-- For any knot Seifert matrix `V`, `doubleBranchedLattice V` is nondegenerate. -/
theorem isNondegenerate_doubleBranchedLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifertMatrix V) :
    (doubleBranchedLattice V).IsNondegenerate :=
  isNondegenerate_ofGramMatrix (Pi.basisFun ℚ ι) (V + Vᵀ)
    (Matrix.isSymm_add_transpose_self V) (by convert hV.det_add_transpose_ne_zero)

/-- The discriminant finite bilinear module `(doubleBranchedLattice V).discriminantBilinearModule`
encoding the double branched cover linking pairing. -/
noncomputable abbrev doubleBranchedBilinearModule {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : IsKnotSeifertMatrix V) : FiniteBilinearModule :=
  @IntegralLattice.discriminantBilinearModule _ _ _ (doubleBranchedLattice V)
    (isNondegenerate_doubleBranchedLattice hV)

/-- Explicit `ℤ`-linear isomorphism
`doubleBranchedBilinearModule V hV ≃ₗ[ℤ] cyclicBranchedHomology 2 V`. -/
noncomputable def doubleBranchedBilinearModuleLinearEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : IsKnotSeifertMatrix V) :
    doubleBranchedBilinearModule V hV ≃ₗ[ℤ] cyclicBranchedHomology 2 V := by
  let L := doubleBranchedLattice V
  let G := V + Vᵀ
  let hG := Matrix.isSymm_add_transpose_self V
  let Gℚ : Matrix ι ι ℚ := G.map (algebraMap ℤ ℚ)
  have hGℚ_unit : IsUnit Gℚ.det := by
    rw [isUnit_iff_ne_zero, show Gℚ.det = (G.det : ℚ) from
      (RingHom.map_det (algebraMap ℤ ℚ) G).symm]
    exact Int.cast_ne_zero.mpr hV.det_add_transpose_ne_zero
  let fwdFun (x : L.dualCarrier) (i : ι) : ℤ :=
    ((mem_ofGramMatrix_basisFun_dualCarrier_iff G hG x.1).mp x.2 i).choose
  have hfwdFun : ∀ (x : L.dualCarrier) (i : ι),
      (fwdFun x i : ℚ) = ∑ j, ((G i j : ℤ) : ℚ) * x.1 j := fun x i ↦
    ((mem_ofGramMatrix_basisFun_dualCarrier_iff G hG x.1).mp x.2 i).choose_spec
  let fwdD : L.dualCarrier →ₗ[ℤ] (ι → ℤ) :=
    { toFun := fwdFun
      map_add' := fun x y ↦ funext fun i ↦ Int.cast_injective (α := ℚ) (by
        rw [Pi.add_apply, Int.cast_add, hfwdFun, hfwdFun, hfwdFun]
        simp [Finset.sum_add_distrib, mul_add])
      map_smul' := fun r x ↦ funext fun i ↦ Int.cast_injective (α := ℚ) (by
        rw [RingHom.id_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, hfwdFun, hfwdFun]
        simp only [SetLike.val_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring) }
  have hbwd_mem : ∀ z : ι → ℤ, Gℚ⁻¹ *ᵥ (fun i ↦ (z i : ℚ)) ∈ L.dualCarrier := fun z ↦
    (mem_ofGramMatrix_basisFun_dualCarrier_iff G hG _).mpr fun i ↦ ⟨z i, by
      have hmul : Gℚ *ᵥ (Gℚ⁻¹ *ᵥ (fun j ↦ (z j : ℚ))) = fun j ↦ (z j : ℚ) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGℚ_unit, Matrix.one_mulVec]
      simpa [Gℚ, Matrix.mulVec, dotProduct] using (congrFun hmul i).symm⟩
  let eD : L.dualCarrier ≃ₗ[ℤ] (ι → ℤ) :=
    LinearEquiv.ofLinearMap fwdD
      { toFun := fun z ↦ ⟨Gℚ⁻¹ *ᵥ (fun i ↦ (z i : ℚ)), hbwd_mem z⟩
        map_add' := fun u v ↦ Subtype.ext (by
          simp only [AddMemClass.coe_add, Pi.add_apply]
          change Gℚ⁻¹ *ᵥ (fun i ↦ ((u + v) i : ℚ)) =
            Gℚ⁻¹ *ᵥ (fun i ↦ (u i : ℚ)) + Gℚ⁻¹ *ᵥ (fun i ↦ (v i : ℚ))
          rw [show (fun i ↦ ((u + v) i : ℚ)) = (fun i ↦ (u i : ℚ)) + (fun i ↦ (v i : ℚ)) from
            funext fun i ↦ by simp, Matrix.mulVec_add])
        map_smul' := fun r u ↦ Subtype.ext (by
          ext i; simp only [Pi.smul_apply, Int.cast_mul, eq_intCast,
            Int.cast_eq, SetLike.mk_smul_mk, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
            Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring) }
      (LinearMap.ext fun z ↦ funext fun i ↦ Int.cast_injective (α := ℚ) (by
        change (fwdFun ⟨Gℚ⁻¹ *ᵥ (fun j ↦ (z j : ℚ)), _⟩ i : ℚ) = (z i : ℚ)
        rw [hfwdFun]
        have hmul : Gℚ *ᵥ (Gℚ⁻¹ *ᵥ (fun j ↦ (z j : ℚ))) = fun j ↦ (z j : ℚ) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGℚ_unit, Matrix.one_mulVec]
        simpa [Gℚ, Matrix.mulVec, dotProduct] using congrFun hmul i))
      (LinearMap.ext fun x ↦ Subtype.ext (by
        have hx : Gℚ *ᵥ x.1 = fun i ↦ (fwdFun x i : ℚ) := funext fun i ↦ by
          simpa [Gℚ, Matrix.mulVec, dotProduct] using (hfwdFun x i).symm
        change Gℚ⁻¹ *ᵥ (fun i ↦ (fwdFun x i : ℚ)) = x.1
        rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGℚ_unit, Matrix.one_mulVec]))
  have hmap : L.carrierInDual.map eD.toLinearMap = LinearMap.range G.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hx' := (mem_ofGramMatrix_basisFun_carrier_iff G hG _).mp
        ((mem_carrierInDual_iff L x).mp hx)
      choose v hv using hx'
      refine ⟨v, funext fun i ↦ Int.cast_injective (α := ℚ) ?_⟩
      change ((G *ᵥ v) i : ℚ) = (fwdFun x i : ℚ)
      rw [hfwdFun]; simp [Matrix.mulVec, dotProduct, ← hv]
    · rintro _ ⟨v, rfl⟩
      have hv_mem : (fun i ↦ (v i : ℚ)) ∈ L.dualCarrier :=
        L.le_dualCarrier ((mem_ofGramMatrix_basisFun_carrier_iff G hG _).mpr fun i ↦ ⟨v i, rfl⟩)
      refine ⟨⟨_, hv_mem⟩, (mem_carrierInDual_iff L _).mpr
        ((mem_ofGramMatrix_basisFun_carrier_iff G hG _).mpr fun i ↦ ⟨v i, rfl⟩), ?_⟩
      ext i; apply Int.cast_injective (α := ℚ)
      change (fwdFun ⟨_, hv_mem⟩ i : ℚ) = ((G *ᵥ v) i : ℚ)
      rw [hfwdFun]; simp [Matrix.mulVec, dotProduct]
  exact (Submodule.Quotient.equiv _ _ eD hmap).trans
    (cyclicBranchedHomologyTwoLinearEquiv V hV).symm

/-- Nonempty additive isomorphism
`doubleBranchedBilinearModule V hV ≃+ cyclicBranchedHomology 2 V`. -/
theorem doubleBranchedBilinearModule_linearEquiv_cyclicBranchedHomologyTwo {ι : Type*} [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι ℤ) (hV : IsKnotSeifertMatrix V) :
    Nonempty (doubleBranchedBilinearModule V hV ≃+ cyclicBranchedHomology 2 V) :=
  ⟨(doubleBranchedBilinearModuleLinearEquiv V hV).toAddEquiv⟩

/-- Unimodular congruence `P * G * Pᵀ` induces an integral lattice isometry between
`ofGramMatrix` lattices. -/
noncomputable def ofGramMatrixCongrIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (hG : G.IsSymm) {P : Matrix ι ι ℤ} (hP : IsUnit P.det)
    (hPG : (P * G * Pᵀ).IsSymm) :
    IntegralLattice.Isometry (ofGramMatrix (Pi.basisFun ℚ ι) G hG)
      (ofGramMatrix (Pi.basisFun ℚ ι) (P * G * Pᵀ) hPG) := by
  let L := ofGramMatrix (Pi.basisFun ℚ ι) G hG
  let M := ofGramMatrix (Pi.basisFun ℚ ι) (P * G * Pᵀ) hPG
  let bL := ofGramMatrix.basis (Pi.basisFun ℚ ι) G hG
  let bM := ofGramMatrix.basis (Pi.basisFun ℚ ι) (P * G * Pᵀ) hPG
  have h1 : Pᵀ * (P⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP, Matrix.transpose_one]
  have h2 : (P⁻¹)ᵀ * Pᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hP, Matrix.transpose_one]
  let f : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
    LinearEquiv.ofLinearMap Pᵀ.mulVecLin (P⁻¹)ᵀ.mulVecLin
      (LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, mulVecLin_apply, mulVecLin_apply,
          Matrix.mulVec_mulVec, h1, Matrix.one_mulVec])
      (LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, mulVecLin_apply, mulVecLin_apply,
          Matrix.mulVec_mulVec, h2, Matrix.one_mulVec])
  let bL' : Module.Basis ι ℤ L := bL.map (bL.equivFun.trans (f.trans bL.equivFun.symm))
  have hbL' : ∀ i : ι, bL' i = ∑ k, P i k • bL k := fun i ↦ by
    change bL.equivFun.symm (Pᵀ *ᵥ bL.equivFun (bL i)) = ∑ k, P i k • bL k
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; simp [Matrix.mulVec, dotProduct, Module.Basis.equivFun_self]
  have hgram : L.gramMatrix bL' = M.gramMatrix bM := by
    rw [gramMatrix_ofGramMatrix]; ext i j
    rw [gramMatrix_apply, hbL', hbL']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [L, bL]; simp only [integralForm_ofGramMatrix_apply]
    calc ∑ l, P j l * ∑ k, P i k * G k l
        = ∑ l, (∑ k, P i k * G k l) * P j l := Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (P * G * Pᵀ) i j := by simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Isometry.ofGramMatrixEq bL' bM hgram

/-- Reindexing along `e : κ ≃ ι` induces an integral lattice isometry between `ofGramMatrix`
lattices. -/
noncomputable def ofGramMatrixSubmatrixIsometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι ι ℤ) (hG : G.IsSymm) (e : κ ≃ ι) (hGe : (G.submatrix e e).IsSymm) :
    IntegralLattice.Isometry (ofGramMatrix (Pi.basisFun ℚ κ) (G.submatrix e e) hGe)
      (ofGramMatrix (Pi.basisFun ℚ ι) G hG) := by
  let L := ofGramMatrix (Pi.basisFun ℚ κ) (G.submatrix e e) hGe
  let M := ofGramMatrix (Pi.basisFun ℚ ι) G hG
  let bL := ofGramMatrix.basis (Pi.basisFun ℚ κ) (G.submatrix e e) hGe
  let bM := (ofGramMatrix.basis (Pi.basisFun ℚ ι) G hG).reindex e.symm
  have hgram : L.gramMatrix bL = M.gramMatrix bM := by
    rw [gramMatrix_ofGramMatrix, gramMatrix_reindex, gramMatrix_ofGramMatrix]
    ext a b; simp [Equiv.symm_symm]
  exact Isometry.ofGramMatrixEq bL bM hgram

private noncomputable def doubleBranchedSubmatrixIsometry {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (V : Matrix ι ι ℤ) (e : κ ≃ ι)
    (hV : IsKnotSeifertMatrix V) (hVe : IsKnotSeifertMatrix (V.submatrix e e)) :
    FiniteBilinearModule.Isometry
      (doubleBranchedBilinearModule (V.submatrix e e) hVe)
      (doubleBranchedBilinearModule V hV) := by
  let _ : (doubleBranchedLattice V).IsNondegenerate := isNondegenerate_doubleBranchedLattice hV
  let _ : (doubleBranchedLattice (V.submatrix e e)).IsNondegenerate :=
    isNondegenerate_doubleBranchedLattice hVe
  let L := ofGramMatrix (Pi.basisFun ℚ κ) ((V + Vᵀ).submatrix e e)
    ((isSymm_add_transpose_self V).submatrix _)
  have hEq : doubleBranchedLattice (V.submatrix e e) = L := by
    congr 1
  let _ : L.IsNondegenerate := by convert isNondegenerate_doubleBranchedLattice hVe; exact hEq.symm
  exact (IntegralLattice.Isometry.ofEq hEq).discriminantBilinearIsometry.trans
    (ofGramMatrixSubmatrixIsometry (V +
      Vᵀ) (isSymm_add_transpose_self V) e _).discriminantBilinearIsometry

private lemma enlargeColumn_add_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (ξ : ι → ℤ) :
    let P : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ :=
      fromBlocks 1 (Matrix.of fun i ↦ ![0, ξ i]) 0 1
    IsUnit P.det ∧
      enlargeColumn V ξ + (enlargeColumn V ξ)ᵀ =
        P * fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0] * Pᵀ := by
  intro P; refine ⟨?_, ?_⟩
  · dsimp only [P]; rw [det_fromBlocks_zero₂₁, det_one, det_one, mul_one]; exact isUnit_one
  · ext a b; dsimp only [P]
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    rcases a with i | i <;> rcases b with j | j
    · simp [enlargeColumn_apply_inl_inl, Matrix.one_apply]
    · fin_cases j <;> simp [enlargeColumn_apply_inl_inr_zero, enlargeColumn_apply_inl_inr_one,
        enlargeColumn_apply_inr_inl, Matrix.one_apply]
    · fin_cases i <;> simp [enlargeColumn_apply_inl_inr_zero, enlargeColumn_apply_inl_inr_one,
        enlargeColumn_apply_inr_inl, Matrix.one_apply]
    · fin_cases i <;> fin_cases j <;> simp [enlargeColumn_apply_inr_zero_inr_zero,
        enlargeColumn_apply_inr_zero_inr_one, enlargeColumn_apply_inr_one_inr_zero,
        enlargeColumn_apply_inr_one_inr_one]

private lemma isSymm_fromBlocks_hyp {ι : Type*} (V : Matrix ι ι ℤ) :
    (fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0] : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ).IsSymm := by
  rw [IsSymm, fromBlocks_transpose, transpose_zero, (isSymm_add_transpose_self V).eq]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma det_fromBlocks_hyp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : IsKnotSeifertMatrix V) :
    let _ := Classical.propDecidable
    (fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0] : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ).det ≠ 0 := by
  have h2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by decide
  have hd : (V + Vᵀ).det ≠ 0 := hV.det_add_transpose_ne_zero
  intro _
  have hdet : (fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0] : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℤ).det =
      (V + Vᵀ).det * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    convert Matrix.det_fromBlocks_zero₂₁ (V + Vᵀ) 0 !![0, 1; 1, 0]
  have h2' : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by convert h2
  have hd' : (V + Vᵀ).det ≠ 0 := by convert hd
  rw [hdet, h2', mul_neg_one, ne_eq, neg_eq_zero]
  exact hd'

private noncomputable def hyperbolicSumDiscriminantIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℤ) (hV : IsKnotSeifertMatrix V) :
    FiniteBilinearModule.Isometry
      (@IntegralLattice.discriminantBilinearModule _ _ _
        (ofGramMatrix (Pi.basisFun ℚ (ι ⊕ Fin 2)) (fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0])
          (isSymm_fromBlocks_hyp V))
        (isNondegenerate_ofGramMatrix (Pi.basisFun ℚ (ι ⊕ Fin 2)) _ (isSymm_fromBlocks_hyp V)
          (by convert det_fromBlocks_hyp V hV)))
      (doubleBranchedBilinearModule V hV) := by
  let _ : (doubleBranchedLattice V).IsNondegenerate := isNondegenerate_doubleBranchedLattice hV
  let _ : hyperbolicPlane.IsNondegenerate :=
    ⟨(discriminant_pos_iff hyperbolicPlane).mp (by rw [hyperbolicPlane_discriminant]; decide)⟩
  let _ : Subsingleton hyperbolicPlane.discriminantBilinearModule :=
    (Nat.card_eq_one_iff_unique.mp (by
      change Nat.card (DiscriminantGroup hyperbolicPlane) = 1
      rw [natCard_discriminantGroup, hyperbolicPlane_discriminant])).1
  let L0 := ofGramMatrix (Pi.basisFun ℚ (ι ⊕ Fin 2))
    (fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0]) (isSymm_fromBlocks_hyp V)
  let _ : L0.IsNondegenerate := isNondegenerate_ofGramMatrix (Pi.basisFun ℚ (ι ⊕ Fin 2)) _
    (isSymm_fromBlocks_hyp V) (by convert det_fromBlocks_hyp V hV)
  let bL0 := ofGramMatrix.basis (Pi.basisFun ℚ (ι ⊕ Fin 2))
    (fromBlocks (V + Vᵀ) 0 0 !![0, 1; 1, 0]) (isSymm_fromBlocks_hyp V)
  let bSum := orthogonalSumBasis (doubleBranchedLattice V) hyperbolicPlane
    (ofGramMatrix.basis (Pi.basisFun ℚ ι) (V + Vᵀ) (isSymm_add_transpose_self V))
    hyperbolicPlaneBasis
  have hgram : L0.gramMatrix bL0 =
      ((doubleBranchedLattice V).orthogonalSum hyperbolicPlane).gramMatrix bSum := by
    rw [gramMatrix_ofGramMatrix, gramMatrix_orthogonalSum, gramMatrix_ofGramMatrix,
      gramMatrix_hyperbolicPlaneBasis]
  let e1 := (Isometry.ofGramMatrixEq bL0 bSum hgram).discriminantBilinearIsometry
  let e2 := (doubleBranchedLattice V).discriminantBilinearIsometryOrthogonalSum hyperbolicPlane
  let e3 : FiniteBilinearModule.Isometry
      ((doubleBranchedBilinearModule V hV).prod hyperbolicPlane.discriminantBilinearModule)
      (doubleBranchedBilinearModule V hV) :=
    { toAddEquiv :=
        { toFun := fun p ↦ p.1, invFun := fun x ↦ (x, 0)
          left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      map_pairing' := fun x y ↦ by
        rw [FiniteBilinearModule.prod_pairing,
          show hyperbolicPlane.discriminantBilinearModule.pairing x.2 y.2 = 0 from by
            rw [Subsingleton.elim x.2 0, FiniteBilinearModule.pairing_zero_left]]; simp }
  exact (e1.trans e2).trans e3

private noncomputable def enlargedDiscriminantIsometry {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ)
    (Wfin : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (hWfin : Wfin = W.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    {P : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ} (hP : IsUnit P.det)
    (hmat : W + Wᵀ = P * fromBlocks (M + Mᵀ) 0 0 !![0, 1; 1, 0] * Pᵀ)
    (hM : IsKnotSeifertMatrix M) (hW : IsKnotSeifertMatrix Wfin) :
    FiniteBilinearModule.Isometry
      (doubleBranchedBilinearModule M hM) (doubleBranchedBilinearModule Wfin hW) := by
  subst hWfin
  let L1 := ofGramMatrix (Pi.basisFun ℚ _) (W + Wᵀ) (isSymm_add_transpose_self _)
  let L0 := ofGramMatrix (Pi.basisFun ℚ (Fin n ⊕ Fin 2))
    (fromBlocks (M + Mᵀ) 0 0 !![0, 1; 1, 0]) (isSymm_fromBlocks_hyp M)
  have hW_knot : IsKnotSeifertMatrix W :=
    (isKnotSeifertMatrix_submatrix_iff W finSumFinEquiv.symm).mp hW
  let _ : L1.IsNondegenerate := isNondegenerate_doubleBranchedLattice hW_knot
  let _ : L0.IsNondegenerate := isNondegenerate_ofGramMatrix (Pi.basisFun ℚ (Fin n ⊕ Fin 2)) _
    (isSymm_fromBlocks_hyp M) (by convert det_fromBlocks_hyp M hM)
  let eCongr : IntegralLattice.Isometry L0 L1 :=
    (ofGramMatrixCongrIsometry (fromBlocks (M + Mᵀ) 0 0 !![0, 1; 1, 0]) (isSymm_fromBlocks_hyp M)
      hP (hmat ▸ isSymm_add_transpose_self _)).trans
      (IntegralLattice.Isometry.ofEq (by congr 1; exact hmat.symm))
  exact ((hyperbolicSumDiscriminantIsometry M hM).symm.trans
    eCongr.discriminantBilinearIsometry).trans
    (doubleBranchedSubmatrixIsometry W finSumFinEquiv.symm hW_knot hW).symm

/-- S-equivalent knot Seifert matrices have isometric `doubleBranchedBilinearModule`s. -/
theorem sEquivalent_nonempty_doubleBranchedBilinearIsometry {V W : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.SEquivalent V W)
    (hV : IsKnotSeifertMatrix V.2) (hW : IsKnotSeifertMatrix W.2) :
    Nonempty (FiniteBilinearModule.Isometry
      (doubleBranchedBilinearModule V.2 hV) (doubleBranchedBilinearModule W.2 hW)) := by
  refine IntegralSquareMatrix.SEquivalent.induction
    (motive := fun A B ↦ ∀ (hA : IsKnotSeifertMatrix A.2) (hB : IsKnotSeifertMatrix B.2),
      Nonempty (FiniteBilinearModule.Isometry
        (doubleBranchedBilinearModule A.2 hA) (doubleBranchedBilinearModule B.2 hB)))
    (fun hmove hA hB ↦ ?_) (fun A hA₁ hA₂ ↦ ⟨FiniteBilinearModule.Isometry.refl _⟩)
    (fun _ ih hB hA ↦ let ⟨e⟩ := ih hA hB; ⟨e.symm⟩)
    (fun {A B C} hAB _ ih₁ ih₂ hA hC ↦ by
      have hB : IsKnotSeifertMatrix B.2 := (sEquivalent_isKnotSeifertMatrix_iff hAB).mp hA
      exact let ⟨e₁⟩ := ih₁ hA hB; let ⟨e₂⟩ := ih₂ hB hC; ⟨e₁.trans e₂⟩)
    h hV hW
  cases hmove with
  | congr M P hP =>
    have hPG : P * M * Pᵀ + (P * M * Pᵀ)ᵀ = P * (M + Mᵀ) * Pᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc, mul_add, add_mul]
    let _ : (doubleBranchedLattice M).IsNondegenerate := isNondegenerate_doubleBranchedLattice hA
    let _ : (doubleBranchedLattice (P * M * Pᵀ)).IsNondegenerate :=
      isNondegenerate_doubleBranchedLattice hB
    let eLat : IntegralLattice.Isometry (doubleBranchedLattice M)
        (doubleBranchedLattice (P * M * Pᵀ)) :=
      (ofGramMatrixCongrIsometry (M + Mᵀ) (isSymm_add_transpose_self M) hP
        (hPG ▸ isSymm_add_transpose_self _)).trans
        (IntegralLattice.Isometry.ofEq (by congr 1; exact hPG.symm))
    exact ⟨eLat.discriminantBilinearIsometry⟩
  | enlargeColumn M ξ =>
    obtain ⟨hP, hmat⟩ := enlargeColumn_add_transpose_eq M ξ
    exact ⟨enlargedDiscriminantIsometry M (enlargeColumn M ξ) (enlargeColumnFin M ξ)
      (enlargeColumnFin_def M ξ) hP hmat hA hB⟩
  | enlargeRow M η =>
    obtain ⟨hP, hmat⟩ := enlargeColumn_add_transpose_eq M η
    have hrow : enlargeRow M η + (enlargeRow M η)ᵀ = enlargeColumn M η + (enlargeColumn M η)ᵀ := by
      ext i j; rcases i with i | i <;> rcases j with j | j
      · simp [enlargeRow_apply_inl_inl, enlargeColumn_apply_inl_inl]
      · fin_cases j <;> simp [enlargeRow_apply_inl_inr, enlargeRow_apply_inr_zero_inl,
          enlargeRow_apply_inr_one_inl, enlargeColumn_apply_inl_inr_zero,
          enlargeColumn_apply_inl_inr_one, enlargeColumn_apply_inr_inl]
      · fin_cases i <;> simp [enlargeRow_apply_inl_inr, enlargeRow_apply_inr_zero_inl,
          enlargeRow_apply_inr_one_inl, enlargeColumn_apply_inl_inr_zero,
          enlargeColumn_apply_inl_inr_one, enlargeColumn_apply_inr_inl]
      · fin_cases i <;> fin_cases j <;> simp [enlargeRow_apply_inr_zero_inr_zero,
          enlargeRow_apply_inr_zero_inr_one, enlargeRow_apply_inr_one_inr_zero,
          enlargeRow_apply_inr_one_inr_one, enlargeColumn_apply_inr_zero_inr_zero,
          enlargeColumn_apply_inr_zero_inr_one, enlargeColumn_apply_inr_one_inr_zero,
          enlargeColumn_apply_inr_one_inr_one]
    exact ⟨enlargedDiscriminantIsometry M (enlargeRow M η) (enlargeRowFin M η)
      (enlargeRowFin_def M η) hP (hrow.trans hmat) hA hB⟩

/-- Any two Seifert matrices representing the same knot `K` have isometric
`doubleBranchedBilinearModule`s. -/
theorem representsKnot_nonempty_doubleBranchedBilinearIsometry {K : BraidKnotQuotient}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {V : Matrix ι ι ℤ} {W : Matrix κ κ ℤ}
    (hV_rep : RepresentsKnot K V) (hW_rep : RepresentsKnot K W)
    (hV : IsKnotSeifertMatrix V) (hW : IsKnotSeifertMatrix W) :
    Nonempty (FiniteBilinearModule.Isometry
      (doubleBranchedBilinearModule V hV) (doubleBranchedBilinearModule W hW)) := by
  have hVf : IsKnotSeifertMatrix
      (V.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm) :=
    (isKnotSeifertMatrix_submatrix_iff V _).mpr hV
  have hWf : IsKnotSeifertMatrix
      (W.submatrix (Fintype.equivFin κ).symm (Fintype.equivFin κ).symm) :=
    (isKnotSeifertMatrix_submatrix_iff W _).mpr hW
  obtain ⟨eMid⟩ := sEquivalent_nonempty_doubleBranchedBilinearIsometry
    (hV_rep.sEquivalent hW_rep) hVf hWf
  exact ⟨((doubleBranchedSubmatrixIsometry V _ hV hVf).symm.trans eMid).trans
    (doubleBranchedSubmatrixIsometry W _ hW hWf)⟩

/-- For any finite additive commutative group `G`, `moduleMinGen ℤ G` equals
`TauCeti.FiniteBilinearModule.minGenerators G`. -/
theorem moduleMinGen_int_eq_minGenerators (G : Type*) [AddCommGroup G] [Finite G] :
    moduleMinGen ℤ G = TauCeti.FiniteBilinearModule.minGenerators G := by
  let _ := Fintype.ofFinite G; classical
  have hfin : Module.Finite ℤ G := Module.Finite.of_surjective
    (Fintype.linearCombination ℤ (id : G → G)) fun x ↦ ⟨Pi.single x 1, by simp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := TauCeti.FiniteBilinearModule.exists_generating_tuple G
    have hmem : ∀ x, x ∈ AddSubgroup.closure (Set.range s) →
        x ∈ Submodule.span ℤ (Set.range s) := fun x hx ↦ by
      induction hx using AddSubgroup.closure_induction with
      | mem _ h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add _ _ _ _ ha hb => exact add_mem ha hb
      | neg _ _ h => exact neg_mem h
    exact moduleMinGen_le_of_span_eq_top s
      (eq_top_iff.mpr fun g _ ↦ hmem g (hs ▸ AddSubgroup.mem_top g))
  · obtain ⟨s, hs⟩ := exists_span_eq_top_of_moduleMinGen ℤ G
    refine TauCeti.FiniteBilinearModule.minGenerators_le_of_span s
      (eq_top_iff.mpr fun g _ ↦ ?_)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hs ▸ Submodule.mem_top : g ∈ Submodule.span ℤ (Set.range s))
    rw [← hc]
    exact sum_mem fun i _ ↦
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (c i)

/-- For any finite abelian group `G` and prime `p`, the `p`-rank `pRank G p` is at most
`TauCeti.FiniteBilinearModule.minGenerators G`. -/
theorem pRank_le_minGenerators {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) :
    AddCommGroup.pRank G p ≤ TauCeti.FiniteBilinearModule.minGenerators G := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite G; classical
  obtain ⟨s, hs_add⟩ := TauCeti.FiniteBilinearModule.exists_generating_tuple G
  have hmem : ∀ x, x ∈ AddSubgroup.closure (Set.range s) →
      x ∈ Submodule.span ℤ (Set.range s) := fun x hx ↦ by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => exact Submodule.subset_span h
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | neg _ _ h => exact neg_mem h
  have hs : Submodule.span ℤ (Set.range s) = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ hmem g (hs_add ▸ AddSubgroup.mem_top g)
  let k := TauCeti.FiniteBilinearModule.minGenerators G
  let H := AddCommGroup.nsmulSubgroup G p
  let q : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have hp_kill : ∀ x : G ⧸ H, (zmultiplesHom (G ⧸ H) x) (p : ℤ) = 0 := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    rw [zmultiplesHom_apply, natCast_zsmul, ← map_nsmul, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_nsmulSubgroup_iff]; exact ⟨g, rfl⟩
  let gHom : (Fin k → ZMod p) →+ (G ⧸ H) :=
    { toFun := fun c ↦ ∑ i : Fin k, ZMod.lift p ⟨zmultiplesHom (G ⧸ H) (q (s i)), hp_kill _⟩ (c i)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib] }
  have hg_surj : Function.Surjective gHom := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hs ▸ Submodule.mem_top : g ∈ Submodule.span ℤ (Set.range s))
    refine ⟨fun i ↦ (c i : ZMod p), ?_⟩
    dsimp only [gHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← hc, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_zsmul]; simp [q]
  have hcard_le : Nat.card (G ⧸ H) ≤ p ^ k := by
    have h1 := Nat.card_le_card_of_surjective gHom hg_surj
    simpa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] using h1
  have hcard_eq : Nat.card (G ⧸ H) = Nat.card (AddSubgroup.torsionBy G (p : ℤ)) :=
    Nat.mul_left_cancel Nat.card_pos <| by
      calc Nat.card H * Nat.card (G ⧸ H) = Nat.card H * H.index := by rw [AddSubgroup.index_eq_card]
        _ = Nat.card G := H.card_mul_index
        _ = Nat.card H * Nat.card (AddSubgroup.torsionBy G (p : ℤ)) :=
            (AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy G p).symm
  rw [hcard_eq, AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp,
    Nat.pow_le_pow_iff_right hp.one_lt] at hcard_le
  exact hcard_le

/-- For any finite abelian group `G` and prime `p`, the `p`-rank `pRank G p` is at most
the minimum number of `ℤ`-module generators `moduleMinGen ℤ G`. -/
theorem pRank_le_moduleMinGen {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) :
    AddCommGroup.pRank G p ≤ moduleMinGen ℤ G :=
  (pRank_le_minGenerators hp).trans_eq (moduleMinGen_int_eq_minGenerators G).symm

end CyclicBranchedCover

end KnotTheory.Unknotting
