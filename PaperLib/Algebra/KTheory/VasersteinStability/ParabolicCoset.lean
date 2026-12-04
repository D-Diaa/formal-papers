/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.DedekindHomologyStability
public import PaperLib.Algebra.KTheory.SteinbergGroup.UnstableK2
public import PaperLib.Algebra.KTheory.SuslinLinearStability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hopf Central-Extension Transgression and Steinberg Parabolic Coset Calculus

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
two reusable components for unstable algebraic `K₂` stability:

1. **Hopf Central-Extension Transgression (`hopfTransgression`, `surjective_hopf_transgression`)**:
   canonical transgression `H₂(G, ℤ) →+ Additive φ.ker` for any central extension
   `1 → φ.ker → E →* G → 1`, proved surjective whenever `commutator E = ⊤` (or whenever `φ.ker`
   lies in a perfect subgroup of `E`) and natural across extension lifts.
2. **Steinberg Lower-Parabolic Coset Invariants (`lastBasisVec_eq_single`, `rawParabolicCoset`,
   `rawParabolicCoset_zero_zero`, `goodParabolicCoset`, `goodParabolicCoset_def`,
   `goodParabolicCoset_one`)**: establishes `S_n`
   conjugation formulas on `upperColHom` and `lowerRowHom`, proves
   `(lowerIndexSubgroup n R ⊔ lowerRowSubgroup n R) ⊓ ker(toStableGL R) ≤ lowerIndexSubgroup n R`,
   establishes disjoint-support transvection commutation, and constructs the well-defined
   `S_n`-equivariant coset map `goodParabolicCoset` on unimodular `n`-columns over rings with
   `Ring.HasStableRange 2 R` (`3 ≤ n`).
-/

public noncomputable section

open CategoryTheory Matrix
open PaperLib.Algebra.KTheory.HomologyStability
open scoped BigOperators commutatorElement Matrix

namespace PaperLib.Algebra.KTheory.VasersteinStability.ParabolicCoset

/-! ### 1. Hopf Central-Extension Transgression and Surjectivity -/

/-- For any central extension `φ : E →* G` (`φ.ker ≤ Subgroup.center E`), the mutual commutator
subgroup `⁅⊤, φ.ker⁆` vanishes (`\label{def:vas-pc-hopf}`). -/
theorem mutualCommutator_eq_bot_of_ker_le_center {E G : Type} [Group E] [Group G] {φ : E →* G}
    (hker : φ.ker ≤ Subgroup.center E) :
    ⁅(⊤ : Subgroup E), φ.ker⁆ = ⊥ :=
  eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun g _ _ hk ↦
    Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hker hk) g)))

/-- **Hopf Central-Extension Transgression**: canonical homomorphism
`H₂(G, ℤ) →+ Additive φ.ker` attached to any central extension `φ : E →* G`
(`Function.Surjective φ`, `φ.ker ≤ Subgroup.center E`), obtained by composing
`groupHomology.presentationTransgression φ hφ` with `φ.ker ⧸ [E, φ.ker] ≃* φ.ker`
(`\label{def:vas-pc-hopf}`). -/
@[expose] def hopfTransgression {E G : Type} [Group E] [Group G] (φ : E →* G)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center E) :
    groupHomology (Rep.trivial ℤ G ℤ) 2 →+ Additive φ.ker :=
  (QuotientGroup.lift (⁅(⊤ : Subgroup E), φ.ker⁆.subgroupOf φ.ker) (MonoidHom.id φ.ker)
    fun _ hx ↦ Subtype.ext (Subgroup.mem_bot.mp
      (mutualCommutator_eq_bot_of_ker_le_center hker ▸ hx))).toAdditive.comp
    (groupHomology.presentationTransgression φ hφ)

/-- Definitional expansion of `hopfTransgression` (`\label{def:vas-pc-hopf}`). -/
theorem hopfTransgression_def {E G : Type} [Group E] [Group G] (φ : E →* G)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center E) :
    hopfTransgression φ hφ hker =
      (QuotientGroup.lift (⁅(⊤ : Subgroup E), φ.ker⁆.subgroupOf φ.ker) (MonoidHom.id φ.ker)
        fun _ hx ↦ Subtype.ext (Subgroup.mem_bot.mp
          (mutualCommutator_eq_bot_of_ker_le_center hker ▸ hx))).toAdditive.comp
        (groupHomology.presentationTransgression φ hφ) :=
  rfl

/-- Whenever `φ.ker ≤ commutator E`, `hopfTransgression φ hφ hker` is surjective
(`\label{thm:vas-pc-hopf-surj}`). -/
theorem surjective_hopf_transgression_of_le_commutator {E G : Type} [Group E] [Group G]
    (φ : E →* G) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center E)
    (hcomm : φ.ker ≤ commutator E) :
    Function.Surjective (hopfTransgression φ hφ hker) := by
  intro y
  let k : φ.ker := Additive.toMul y
  let M : Subgroup φ.ker := ⁅(⊤ : Subgroup E), φ.ker⁆.subgroupOf φ.ker
  let q : Additive (φ.ker ⧸ M) := Additive.ofMul (QuotientGroup.mk k)
  have hq_ker : q ∈ (groupHomology.relatorQuotToAbelianization E φ.ker).ker := by
    rw [AddMonoidHom.mem_ker]
    dsimp only [q, M]
    rw [groupHomology.relatorQuotToAbelianization_mk]
    have hk_ab : Group.Abelianization.of (k : E) = 1 :=
      MonoidHom.mem_ker.mp ((Group.Abelianization.ker_of E).symm ▸ hcomm k.2)
    rw [hk_ab]
    rfl
  rw [← groupHomology.range_presentationTransgression_eq_ker_relatorQuotToAbelianization φ hφ]
    at hq_ker
  rcases hq_ker with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [hopfTransgression_def, AddMonoidHom.comp_apply, hx]
  rfl

/-- **Hopf Central-Extension Transgression Surjection (`surjective_hopf_transgression`)**: for any
central extension `φ : E →* G` (`Function.Surjective φ`, `φ.ker ≤ Subgroup.center E`) whose total
group `E` is perfect (`commutator E = ⊤`), `hopfTransgression φ hφ hker` is surjective onto
`Additive φ.ker` (`\label{thm:vas-pc-hopf-surj}`). -/
theorem surjective_hopf_transgression {E G : Type} [Group E] [Group G] (φ : E →* G)
    (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center E)
    (hperf : commutator E = ⊤) :
    Function.Surjective (hopfTransgression φ hφ hker) :=
  surjective_hopf_transgression_of_le_commutator φ hφ hker
    fun _ _ ↦ hperf ▸ Subgroup.mem_top _

/-- If `φ.ker` is contained in a subgroup `P ≤ E` satisfying `⁅P, P⁆ = P`, then
`hopfTransgression φ hφ hker` is surjective (`\label{thm:vas-pc-hopf-surj}`). -/
theorem surjective_hopf_transgression_of_perfect_sub {E G : Type} [Group E] [Group G]
    (φ : E →* G) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center E)
    {P : Subgroup E} (hKP : φ.ker ≤ P) (hP : ⁅P, P⁆ = P) :
    Function.Surjective (hopfTransgression φ hφ hker) :=
  surjective_hopf_transgression_of_le_commutator φ hφ hker
    (hKP.trans (hP ▸ Subgroup.commutator_mono le_top le_top))

/-- **Naturality of `hopfTransgression`** across any morphism `(ψt, ψ)` of central extensions
satisfying `φ₂.comp ψt = ψ.comp φ₁` (`\label{thm:vas-pc-hopf-surj}`). -/
theorem hopfTransgression_naturality {E₁ E₂ G₁ G₂ : Type}
    [Group E₁] [Group E₂] [Group G₁] [Group G₂]
    {φ₁ : E₁ →* G₁} (hφ₁ : Function.Surjective φ₁) (hker₁ : φ₁.ker ≤ Subgroup.center E₁)
    {φ₂ : E₂ →* G₂} (hφ₂ : Function.Surjective φ₂) (hker₂ : φ₂.ker ≤ Subgroup.center E₂)
    {ψ : G₁ →* G₂} (ψt : E₁ →* E₂) (hcomm : φ₂.comp ψt = ψ.comp φ₁)
    (x : groupHomology (Rep.trivial ℤ G₁ ℤ) 2) :
    ((hopfTransgression φ₂ hφ₂ hker₂
        ((groupHomology.map ψ (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψ).toRes 2).hom x)).toMul :
      E₂) = ψt ((hopfTransgression φ₁ hφ₁ hker₁ x).toMul : E₁) := by
  rw [hopfTransgression_def, hopfTransgression_def, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, groupHomology.presentationTransgression_naturality hφ₁ hφ₂ ψt hcomm]
  generalize groupHomology.presentationTransgression φ₁ hφ₁ x = q
  obtain ⟨r, rfl⟩ : ∃ r : φ₁.ker, Additive.ofMul (QuotientGroup.mk r) = q :=
    ⟨Quotient.out q.toMul, by simp [QuotientGroup.mk]⟩
  rw [groupHomology.relatorQuotMap_mk]
  rfl

/-! ### 2. Steinberg Unipotent Parabolic Subgroups and Coset Invariants -/

/-- Dot-product characterization of `Module.IsUnimodular R u` on `Fin m → R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem isUnimodular_pi_iff_dot {m : ℕ} {R : Type} [CommRing R] {u : Fin m → R} :
    Module.IsUnimodular R u ↔ ∃ b : Fin m → R, b ⬝ᵥ u = 1 := by
  rw [Module.isUnimodular_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i ↦ φ (Pi.single i 1), ?_⟩
    have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : R) :=
      funext fun j ↦ by simp [Pi.single_apply]
    conv_rhs => rw [← hφ, hu]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  · rintro ⟨b, hb⟩
    refine ⟨{ toFun := fun v ↦ b ⬝ᵥ v
              map_add' := fun x y ↦ dotProduct_add b x y
              map_smul' := fun r x ↦ by simp [dotProduct_smul, smul_eq_mul] }, hb⟩

/-- Identification `(SteinbergGroup.ofUnstable R m).range = SteinbergGroup.lowerIndexSubgroup m R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem range_ofUnstable_eq_lowerIndex (m : ℕ) (R : Type) [Ring R] :
    (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R m).range =
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup m R := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have hmem : y ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup m R).comap
        (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R m) := by
      have htop : y ∈ (⊤ : Subgroup (UnstableSteinbergGroup m R)) := Subgroup.mem_top y
      rw [← PaperLib.Algebra.KTheory.IndexedSteinbergGroup.closure_range_gen] at htop
      refine (Subgroup.closure_le _).mpr ?_ htop
      rintro _ ⟨i, j, hij, r, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, SteinbergGroup.ofUnstable_gen]
      exact PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup i.isLt j.isLt
        (Fin.val_injective.ne hij) r
    exact hmem
  · rw [PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨p, q, hpq, s, rfl⟩
    refine ⟨PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hpq s, ?_⟩
    simp [PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable_gen]

/-- Every element of `lowerIndexSubgroup m R` maps into `elementarySubgroup (Fin m) R` under
`toStableGL R` (`\label{prop:vas-pc-parabolic}`). -/
theorem exists_elemGL_of_mem_lowerIndex {m : ℕ} {R : Type} [Ring R]
    {g : SteinbergGroup R} (hg : g ∈ SteinbergGroup.lowerIndexSubgroup m R) :
    ∃ A ∈ TauCeti.elementarySubgroup (Fin m) R,
      SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R m A := by
  rw [← range_ofUnstable_eq_lowerIndex m R] at hg
  rcases hg with ⟨y, rfl⟩
  refine ⟨(AlgebraicKTheory.toElementary m R y : GL (Fin m) R),
    (AlgebraicKTheory.toElementary m R y).2, ?_⟩
  have hcomm : (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).comp
      (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R m) =
      ((TauCeti.StableGeneralLinearGroup.of R m).comp
        (TauCeti.elementarySubgroup (Fin m) R).subtype).comp
        (AlgebraicKTheory.toElementary m R) := by
    ext i j hij r
    simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable_gen,
      Subgroup.coe_subtype, AlgebraicKTheory.toElementary_gen]
    exact SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r
  exact DFunLike.congr_fun hcomm y

/-- Every matrix in `elementarySubgroup (Fin m) R` lifts to `lowerIndexSubgroup m R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem exists_lowerIndex_of_elemGL {m : ℕ} {R : Type} [Ring R]
    {A : GL (Fin m) R} (hA : A ∈ TauCeti.elementarySubgroup (Fin m) R) :
    ∃ g ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup m R,
      SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R m A := by
  obtain ⟨y, hy⟩ := AlgebraicKTheory.toElementary_surjective m R ⟨A, hA⟩
  refine ⟨PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R m y,
    range_ofUnstable_eq_lowerIndex m R ▸ ⟨y, rfl⟩, ?_⟩
  have hcomm : (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).comp
      (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable R m) =
      ((TauCeti.StableGeneralLinearGroup.of R m).comp
        (TauCeti.elementarySubgroup (Fin m) R).subtype).comp
        (AlgebraicKTheory.toElementary m R) := by
    ext i j hij r
    simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable_gen,
      Subgroup.coe_subtype, AlgebraicKTheory.toElementary_gen]
    exact SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r
  have hy_val : (AlgebraicKTheory.toElementary m R y : GL (Fin m) R) = A := congrArg Subtype.val hy
  exact (DFunLike.congr_fun hcomm y).trans
    (congrArg (TauCeti.StableGeneralLinearGroup.of R m) hy_val)

/-- Membership of `upperColHom n R (Multiplicative.ofAdd v)` in `lowerIndexSubgroup (n + 1) R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem upperCol_mem_lowerSucc {n : ℕ} {R : Type} [Ring R] (v : Fin n → R) :
    PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd v) ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R := by
  have hr : PaperLib.Algebra.KTheory.SteinbergGroup.upperColSubgroup n R ≤
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R := by
    rw [PaperLib.Algebra.KTheory.SteinbergGroup.upperColSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨i, r, rfl⟩
    exact SteinbergGroup.gen_mem_lowerIndexSubgroup (Nat.lt_succ_of_lt i.isLt)
      (Nat.lt_succ_self n) i.isLt.ne r
  exact hr (SteinbergGroup.range_upperColHom n R ▸ ⟨Multiplicative.ofAdd v, rfl⟩)

/-- Membership of `lowerRowHom n R (Multiplicative.ofAdd w)` in `lowerIndexSubgroup (n + 1) R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem lowerRow_mem_lowerSucc {n : ℕ} {R : Type} [Ring R] (w : Fin n → R) :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R := by
  have hr : PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R ≤
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R := by
    rw [PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨j, r, rfl⟩
    exact PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup (Nat.lt_succ_self n)
      (Nat.lt_succ_of_lt j.isLt) j.isLt.ne' r
  exact hr (SteinbergGroup.range_lowerRowHom n R ▸ ⟨Multiplicative.ofAdd w, rfl⟩)

private theorem list_ofFn_prod_single_one {n : ℕ} {G : Type*} [Monoid G] (f : Fin n → G)
    (i₀ : Fin n) (hz : ∀ j : Fin n, j ≠ i₀ → f j = 1) :
    (List.ofFn f).prod = f i₀ := by
  induction n with
  | zero => exact i₀.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j₀, rfl⟩
    · have htail : (List.ofFn fun j : Fin n ↦ f j.succ) = List.replicate n 1 :=
        List.ext_get (by simp) fun k hk1 _ ↦ by
          have hk : k < n := by simpa using hk1
          simpa using hz (Fin.succ ⟨k, hk⟩) (Fin.succ_ne_zero ⟨k, hk⟩)
      rw [htail, List.prod_replicate, one_pow, mul_one]
    · rw [hz 0 (Fin.succ_ne_zero j₀).symm, one_mul]
      exact ih (fun j ↦ f j.succ) j₀ fun j hj ↦ hz j.succ (Fin.succ_inj.ne.mpr hj)

/-- Evaluation of `upperColHom n R` on a single coordinate `Pi.single i r`
(`\label{prop:vas-pc-parabolic}`). -/
theorem upperColHom_single {n : ℕ} {R : Type} [Ring R] [DecidableEq (Fin n)]
    (i : Fin n) (r : R) :
    PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (Pi.single i r)) =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i.isLt.ne r := by
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom_apply]
  refine (list_ofFn_prod_single_one _ i fun j hji ↦ ?_).trans ?_
  · simp [Pi.single_eq_of_ne hji]
  · simp

/-- Evaluation of `lowerRowHom n R` on a single coordinate `Pi.single j r`
(`\label{prop:vas-pc-parabolic}`). -/
theorem lowerRowHom_single {n : ℕ} {R : Type} [Ring R] [DecidableEq (Fin n)]
    (j : Fin n) (r : R) :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd (Pi.single j r)) =
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen j.isLt.ne' r := by
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom_apply]
  refine (list_ofFn_prod_single_one _ j fun k hkj ↦ ?_).trans ?_
  · simp [Pi.single_eq_of_ne hkj]
  · simp

/-- Entrywise expansion of a non-chaining product of elementary transvections
(`\label{prop:vas-pc-parabolic}`). -/
theorem coe_list_prod_transvec {R : Type} [Ring R] {m k : ℕ}
    (row col : Fin k → Fin m) (hne : ∀ i, row i ≠ col i)
    (hnochain : ∀ i j : Fin k, col i ≠ row j) (v : Fin k → R) :
    ((List.ofFn fun i : Fin k ↦ TauCeti.transvectionUnit (hne i) (v i)).prod : GL (Fin m) R).val =
      1 + ∑ i : Fin k, Matrix.single (row i) (col i) (v i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Units.val_mul,
      TauCeti.coe_transvectionUnit_eq_one_add_single,
      ih (fun i ↦ row i.succ) (fun i ↦ col i.succ) (fun i ↦ hne i.succ)
        (fun i j ↦ hnochain i.succ j.succ) (fun i ↦ v i.succ)]
    have hmul0 : Matrix.single (row 0) (col 0) (v 0) *
        ∑ i : Fin k, Matrix.single (row i.succ) (col i.succ) (v i.succ) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦
        Matrix.single_mul_single_of_ne _ _ _ _ (hnochain 0 i.succ) _
    simp only [mul_add, add_mul, mul_one, one_mul, hmul0, add_zero, add_assoc]

private theorem toStableGL_upperColHom {n : ℕ} {R : Type} [Ring R] (v : Fin n → R) :
    ∃ U : GL (Fin (n + 1)) R,
      PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R
          (PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd v)) =
        TauCeti.StableGeneralLinearGroup.of R (n + 1) U ∧
      U.val = 1 + ∑ i : Fin n, Matrix.single i.castSucc (Fin.last n) (v i) := by
  let U : GL (Fin (n + 1)) R :=
    (List.ofFn fun i : Fin n ↦ TauCeti.transvectionUnit (Fin.castSucc_ne_last i) (v i)).prod
  refine ⟨U, ?_, coe_list_prod_transvec Fin.castSucc (fun _ ↦ Fin.last n)
    Fin.castSucc_ne_last (fun _ j ↦ (Fin.castSucc_ne_last j).symm) v⟩
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom_apply, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
  exact PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt (M := n + 1)
    (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_self n) i.isLt.ne (v i)

private theorem toStableGL_lowerRowHom {n : ℕ} {R : Type} [Ring R] (w : Fin n → R) :
    ∃ L : GL (Fin (n + 1)) R,
      PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R
          (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w)) =
        TauCeti.StableGeneralLinearGroup.of R (n + 1) L ∧
      L.val = 1 + ∑ j : Fin n, Matrix.single (Fin.last n) j.castSucc (w j) := by
  let L : GL (Fin (n + 1)) R :=
    (List.ofFn fun j : Fin n ↦
      TauCeti.transvectionUnit (Fin.castSucc_ne_last j).symm (w j)).prod
  refine ⟨L, ?_, coe_list_prod_transvec (fun _ ↦ Fin.last n) Fin.castSucc
    (fun j ↦ (Fin.castSucc_ne_last j).symm) (fun i _ ↦ Fin.castSucc_ne_last i) w⟩
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom_apply, map_list_prod, map_list_prod,
    List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
  exact PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt (M := n + 1)
    (Nat.lt_succ_self n) (Nat.lt_succ_of_lt j.isLt) j.isLt.ne' (w j)

private theorem mul_single_mul_apply {m : ℕ} {R : Type} [Ring R]
    (M N : Matrix (Fin m) (Fin m) R) (r c p q : Fin m) (x : R) :
    (M * Matrix.single r c x * N) p q = M p r * x * N c q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp
    · exact fun k _ hk ↦ by simp [hk.symm]
    · exact fun hr ↦ absurd (Finset.mem_univ _) hr
  · intro k _ hk
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ ↦ by simp [hk.symm], zero_mul]
  · exact fun hc ↦ absurd (Finset.mem_univ _) hc

private theorem stabilizeGL_succ_last_last {n : ℕ} {R : Type} [Ring R] (B : GL (Fin n) R) :
    (TauCeti.stabilizeGL R (Nat.le_succ n) B).val (Fin.last n) (Fin.last n) = 1 := by
  rw [TauCeti.coe_stabilizeGL_apply]
  simp

private theorem stabilizeGL_succ_last_castSucc {n : ℕ} {R : Type} [Ring R]
    (B : GL (Fin n) R) (j : Fin n) :
    (TauCeti.stabilizeGL R (Nat.le_succ n) B).val (Fin.last n) j.castSucc = 0 := by
  rw [TauCeti.coe_stabilizeGL_apply]
  simp [(Fin.castSucc_ne_last j).symm]

private theorem stabilizeGL_succ_castSucc_last {n : ℕ} {R : Type} [Ring R]
    (B : GL (Fin n) R) (i : Fin n) :
    (TauCeti.stabilizeGL R (Nat.le_succ n) B).val i.castSucc (Fin.last n) = 0 := by
  rw [TauCeti.coe_stabilizeGL_apply]
  simp [Fin.castSucc_ne_last i]

private theorem stabilizeGL_succ_castSucc_castSucc {n : ℕ} {R : Type} [Ring R]
    (B : GL (Fin n) R) (i j : Fin n) :
    (TauCeti.stabilizeGL R (Nat.le_succ n) B).val i.castSucc j.castSucc = B.val i j := by
  rw [TauCeti.coe_stabilizeGL_apply]
  simp [i.isLt, j.isLt]

/-- Conjugation action of `lowerIndexSubgroup n R` on `upperColHom n R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem conj_upperCol_eq {n : ℕ} {R : Type} [Ring R]
    {g : SteinbergGroup R} (hg : g ∈ SteinbergGroup.lowerIndexSubgroup n R)
    {A : GL (Fin n) R}
    (hA : SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R n A)
    (v : Fin n → R) :
    g * PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd v) * g⁻¹ =
      SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (A.val *ᵥ v)) := by
  have hmem1 : g * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd v) * g⁻¹ ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColSubgroup n R :=
    PaperLib.Algebra.KTheory.SteinbergGroup.conj_mem_upperColSubgroup_of_mem_lowerIndexSubgroup hg
      (SteinbergGroup.range_upperColHom n R ▸ ⟨Multiplicative.ofAdd v, rfl⟩)
  have hmem2 : SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (A.val *ᵥ v)) ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColSubgroup n R :=
    PaperLib.Algebra.KTheory.SteinbergGroup.range_upperColHom n R ▸ ⟨_, rfl⟩
  refine SteinbergGroup.injOn_toStableGL_upperColSubgroup n R hmem1 hmem2 ?_
  obtain ⟨U, hU_gl, hU_mat⟩ := toStableGL_upperColHom v
  obtain ⟨U', hU'_gl, hU'_mat⟩ := toStableGL_upperColHom (A.val *ᵥ v)
  have hA1 : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g =
      TauCeti.StableGeneralLinearGroup.of R (n + 1) (TauCeti.stabilizeGL R (Nat.le_succ n) A) :=
    hA.trans (TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n) A).symm
  rw [map_mul, map_mul, map_inv, hA1, hU_gl, hU'_gl, ← map_inv, ← map_mul, ← map_mul]
  refine congrArg (TauCeti.StableGeneralLinearGroup.of R (n + 1)) (Units.ext ?_)
  let SA := TauCeti.stabilizeGL R (Nat.le_succ n) A
  let SB := TauCeti.stabilizeGL R (Nat.le_succ n) A⁻¹
  have hSA_inv : (SA⁻¹).val = SB.val :=
    congrArg Units.val (map_inv (TauCeti.stabilizeGL R (Nat.le_succ n)) A).symm
  change SA.val * U.val * (SA⁻¹).val = U'.val
  rw [hU_mat, hU'_mat, mul_add, mul_one, add_mul, Units.mul_inv, hSA_inv,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  ext p q
  rw [Matrix.sum_apply, Matrix.sum_apply]
  have hlhs : (∑ i : Fin n, (SA.val * Matrix.single i.castSucc (Fin.last n) (v i) * SB.val) p q) =
      ∑ i : Fin n, SA.val p i.castSucc * v i * SB.val (Fin.last n) q :=
    Finset.sum_congr rfl fun i _ ↦ mul_single_mul_apply SA.val SB.val _ _ p q (v i)
  rw [hlhs]
  refine Fin.lastCases ?_ (fun q₀ ↦ ?_) q
  · refine Fin.lastCases ?_ (fun p₀ ↦ ?_) p
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [stabilizeGL_succ_last_castSucc A i, zero_mul, zero_mul],
        Finset.sum_eq_zero fun i _ ↦ by simp]
    · have hrhs : (∑ i : Fin n,
          Matrix.single i.castSucc (Fin.last n) ((A.val *ᵥ v) i)
            (p₀.castSucc : Fin (n + 1)) (Fin.last n)) = (A.val *ᵥ v) p₀ := by
        rw [Finset.sum_eq_single p₀]
        · simp
        · exact fun i _ hi ↦ by
            rw [Matrix.single_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.castSucc_inj.mp h.1) hi
        · exact fun hp ↦ absurd (Finset.mem_univ _) hp
      change (∑ i : Fin n, SA.val p₀.castSucc i.castSucc * v i *
          SB.val (Fin.last n) (Fin.last n)) =
        ∑ i : Fin n, Matrix.single i.castSucc (Fin.last n) ((A.val *ᵥ v) i)
          (p₀.castSucc : Fin (n + 1)) (Fin.last n)
      rw [hrhs, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [stabilizeGL_succ_castSucc_castSucc A p₀ i, stabilizeGL_succ_last_last A⁻¹, mul_one]
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [stabilizeGL_succ_last_castSucc A⁻¹ q₀, mul_zero],
      Finset.sum_eq_zero fun i _ ↦ by simp [(Fin.castSucc_ne_last q₀).symm]]

/-- Conjugation action of `lowerIndexSubgroup n R` on `lowerRowHom n R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem conj_lowerRow_eq {n : ℕ} {R : Type} [Ring R]
    {g : SteinbergGroup R} (hg : g ∈ SteinbergGroup.lowerIndexSubgroup n R)
    {A : GL (Fin n) R}
    (hA : SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R n A)
    (w : Fin n → R) :
    g * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) * g⁻¹ =
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R
        (Multiplicative.ofAdd (Matrix.vecMul w (A⁻¹).val)) := by
  have hmem1 : g * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) * g⁻¹ ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R :=
    PaperLib.Algebra.KTheory.SteinbergGroup.conj_mem_lowerRowSubgroup_of_mem_lowerIndexSubgroup hg
      (SteinbergGroup.range_lowerRowHom n R ▸ ⟨Multiplicative.ofAdd w, rfl⟩)
  have hmem2 : PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R
      (Multiplicative.ofAdd (Matrix.vecMul w (A⁻¹).val)) ∈
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R :=
    PaperLib.Algebra.KTheory.SteinbergGroup.range_lowerRowHom n R ▸ ⟨_, rfl⟩
  refine SteinbergGroup.injOn_toStableGL_lowerRowSubgroup n R hmem1 hmem2 ?_
  obtain ⟨L, hL_gl, hL_mat⟩ := toStableGL_lowerRowHom w
  obtain ⟨L', hL'_gl, hL'_mat⟩ := toStableGL_lowerRowHom (Matrix.vecMul w (A⁻¹).val)
  have hA1 : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g =
      TauCeti.StableGeneralLinearGroup.of R (n + 1) (TauCeti.stabilizeGL R (Nat.le_succ n) A) :=
    hA.trans (TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n) A).symm
  rw [map_mul, map_mul, map_inv, hA1, hL_gl, hL'_gl, ← map_inv, ← map_mul, ← map_mul]
  refine congrArg (TauCeti.StableGeneralLinearGroup.of R (n + 1)) (Units.ext ?_)
  let SA := TauCeti.stabilizeGL R (Nat.le_succ n) A
  let SB := TauCeti.stabilizeGL R (Nat.le_succ n) A⁻¹
  have hSA_inv : (SA⁻¹).val = SB.val :=
    congrArg Units.val (map_inv (TauCeti.stabilizeGL R (Nat.le_succ n)) A).symm
  change SA.val * L.val * (SA⁻¹).val = L'.val
  rw [hL_mat, hL'_mat, mul_add, mul_one, add_mul, Units.mul_inv, hSA_inv,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  ext p q
  rw [Matrix.sum_apply, Matrix.sum_apply]
  have hlhs : (∑ j : Fin n, (SA.val * Matrix.single (Fin.last n) j.castSucc (w j) * SB.val) p q) =
      ∑ j : Fin n, SA.val p (Fin.last n) * w j * SB.val j.castSucc q :=
    Finset.sum_congr rfl fun j _ ↦ mul_single_mul_apply SA.val SB.val _ _ p q (w j)
  rw [hlhs]
  refine Fin.lastCases ?_ (fun p₀ ↦ ?_) p
  · refine Fin.lastCases ?_ (fun q₀ ↦ ?_) q
    · rw [Finset.sum_eq_zero fun j _ ↦ by
        rw [stabilizeGL_succ_castSucc_last A⁻¹ j, mul_zero],
        Finset.sum_eq_zero fun j _ ↦ by simp [Fin.castSucc_ne_last j]]
    · have hrhs : (∑ j : Fin n,
          Matrix.single (Fin.last n) j.castSucc (Matrix.vecMul w (A⁻¹).val j)
            (Fin.last n) (q₀.castSucc : Fin (n + 1))) =
          Matrix.vecMul w (A⁻¹).val q₀ := by
        rw [Finset.sum_eq_single q₀]
        · simp
        · exact fun j _ hj ↦ by
            rw [Matrix.single_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.castSucc_inj.mp h.2) hj
        · exact fun hq ↦ absurd (Finset.mem_univ _) hq
      change (∑ j : Fin n, SA.val (Fin.last n) (Fin.last n) * w j *
          SB.val j.castSucc q₀.castSucc) =
        ∑ j : Fin n, Matrix.single (Fin.last n) j.castSucc (Matrix.vecMul w (A⁻¹).val j)
          (Fin.last n) (q₀.castSucc : Fin (n + 1))
      rw [hrhs, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stabilizeGL_succ_last_last A, one_mul, stabilizeGL_succ_castSucc_castSucc A⁻¹ j q₀]
  · rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [stabilizeGL_succ_castSucc_last A p₀, zero_mul, zero_mul],
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm (Fin.castSucc_ne_last p₀)]

private theorem mem_sup_lowerIndex_lowerRow {n : ℕ} {R : Type} [Ring R]
    {z : PaperLib.Algebra.KTheory.SteinbergGroup R}
    (hz : z ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R ⊔
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R) :
    ∃ g ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R, ∃ w : Fin n → R,
      z = g * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) := by
  let S := PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R
  let H : Subgroup (PaperLib.Algebra.KTheory.SteinbergGroup R) :=
    { carrier := {x | ∃ g ∈ S, ∃ w : Fin n → R,
        x = g * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w)}
      one_mem' := ⟨1, S.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, hg₁, w₁, rfl⟩ ⟨g₂, hg₂, w₂, rfl⟩
        have hconj : g₂⁻¹ * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w₁) *
            (g₂⁻¹)⁻¹ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R :=
          SteinbergGroup.conj_mem_lowerRowSubgroup_of_mem_lowerIndexSubgroup
            (S.inv_mem hg₂) (SteinbergGroup.range_lowerRowHom n R ▸ ⟨_, rfl⟩)
        rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_lowerRowHom n R] at hconj
        rcases hconj with ⟨u, hu⟩
        refine ⟨g₁ * g₂, S.mul_mem hg₁ hg₂, u.toAdd + w₂, ?_⟩
        rw [ofAdd_add, map_mul, ofAdd_toAdd, hu]
        group
      inv_mem' := by
        rintro _ ⟨g, hg, w, rfl⟩
        have hconj : g * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd (-w)) *
            g⁻¹ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R :=
          SteinbergGroup.conj_mem_lowerRowSubgroup_of_mem_lowerIndexSubgroup hg
            (PaperLib.Algebra.KTheory.SteinbergGroup.range_lowerRowHom n R ▸ ⟨_, rfl⟩)
        rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_lowerRowHom n R] at hconj
        rcases hconj with ⟨u, hu⟩
        refine ⟨g⁻¹, S.inv_mem hg, u.toAdd, ?_⟩
        have hw_inv : (SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w))⁻¹ =
            SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd (-w)) := by
          rw [ofAdd_neg, map_inv]
        rw [_root_.mul_inv_rev, hw_inv, ofAdd_toAdd, hu]
        group }
  have hle : S ⊔ PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R ≤ H := sup_le
    (fun g hg ↦ ⟨g, hg, 0, by simp⟩)
    (fun l hl ↦ by
      rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_lowerRowHom n R] at hl
      rcases hl with ⟨u, rfl⟩
      exact ⟨1, S.one_mem, u.toAdd, by simp⟩)
  exact hle hz

/-- Intersection `(lowerIndexSubgroup n R ⊔ lowerRowSubgroup n R) ⊓ ker(toStableGL R) ≤
lowerIndexSubgroup n R` (`\label{prop:vas-pc-parabolic}`). -/
theorem sup_lowerIndex_lowerRow_inf_ker_le {n : ℕ} {R : Type} [Ring R] :
    (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R ⊔
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R) ⊓
      (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker ≤
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R := by
  rintro z ⟨hz_sup, hz_ker⟩
  have hz_one : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R z = 1 := hz_ker
  obtain ⟨g, hg, w, rfl⟩ := mem_sup_lowerIndex_lowerRow hz_sup
  obtain ⟨A, -, hA⟩ := exists_elemGL_of_mem_lowerIndex hg
  obtain ⟨L, hL_gl, hL_mat⟩ := toStableGL_lowerRowHom w
  have hA1 : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R g =
      TauCeti.StableGeneralLinearGroup.of R (n + 1) (TauCeti.stabilizeGL R (Nat.le_succ n) A) :=
    hA.trans (TauCeti.StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n) A).symm
  rw [map_mul, hA1, hL_gl, ← map_mul] at hz_one
  have hprod1 : TauCeti.stabilizeGL R (Nat.le_succ n) A * L = 1 :=
    TauCeti.StableGeneralLinearGroup.of_injective (n + 1) (hz_one.trans (map_one _).symm)
  have hw0 : w = 0 := by
    ext j₀
    have hent := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
      M (Fin.last n) j₀.castSucc) (congrArg Units.val hprod1)
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)] at hent
    · have hlast1 : (TauCeti.stabilizeGL R (Nat.le_succ n) A).val
          (Fin.last n) (Fin.last n) = 1 := by
        simp [TauCeti.coe_stabilizeGL_apply]
      rw [hlast1, one_mul, hL_mat, Matrix.add_apply,
        Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm, zero_add, Matrix.sum_apply,
        Finset.sum_eq_single j₀] at hent
      · simpa [Matrix.single_apply, Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm] using hent
      · exact fun j _ hj ↦ by simp [hj]
      · exact fun hj ↦ absurd (Finset.mem_univ _) hj
    · intro k _ hk
      have h0 : (TauCeti.stabilizeGL R (Nat.le_succ n) A).val (Fin.last n) k = 0 := by
        simp [TauCeti.coe_stabilizeGL_apply, hk.symm]
      rw [h0, zero_mul]
    · exact fun hl ↦ absurd (Finset.mem_univ _) hl
  rw [hw0]
  simpa using hg

/-- Nilpotent rank-one outer-product multiplication `vecMulVec u₁ w * vecMulVec u₂ w = 0` when
`w ⬝ᵥ u₂ = 0` (`\label{prop:vas-pc-parabolic}`). -/
theorem vecMulVec_mul_zero {n : ℕ} {R : Type} [CommRing R]
    (u₁ u₂ w : Fin n → R) (hw : w ⬝ᵥ u₂ = 0) :
    Matrix.vecMulVec u₁ w * Matrix.vecMulVec u₂ w = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum : (∑ k : Fin n, u₁ i * w k * (u₂ k * w j)) = u₁ i * (w ⬝ᵥ u₂) * w j := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simpa [Matrix.vecMulVec_apply, hw] using hsum

private theorem single_col_conj_lowerRow_of_zero {n : ℕ} {R : Type} [CommRing R]
    (i₀ : Fin n) (c : R) (w : Fin n → R) (hw0 : w i₀ = 0) :
    ∃ g₀ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R,
      (∀ (j : Fin n) (r : R), w j = 0 →
        Commute g₀ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen j.isLt.ne r)) ∧
      (∀ A₀ : GL (Fin n) R,
        SteinbergGroup.toStableGL R g₀ = TauCeti.StableGeneralLinearGroup.of R n A₀ →
        A₀.val = 1 + Matrix.vecMulVec (c • Pi.single i₀ (1 : R)) w) ∧
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
          (Multiplicative.ofAdd (c • Pi.single i₀ (1 : R))) *
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) =
      g₀ * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
          (Multiplicative.ofAdd (c • Pi.single i₀ (1 : R))) := by
  classical
  have hfin : ∀ (T : Finset (Fin n)), i₀ ∉ T →
      ∀ w' : Fin n → R, (∀ j ∉ T, w' j = 0) →
      ∃ g₀ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R,
        (∀ (j : Fin n) (r : R), j ∉ T →
          Commute g₀ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen j.isLt.ne r)) ∧
        (∀ (k : Fin n) (s : R), k ≠ i₀ →
          Commute g₀ (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k.isLt.ne' s)) ∧
        (∀ A₀ : GL (Fin n) R,
          SteinbergGroup.toStableGL R g₀ = TauCeti.StableGeneralLinearGroup.of R n A₀ →
          A₀.val = 1 + Matrix.vecMulVec (c • Pi.single i₀ (1 : R)) w') ∧
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c *
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w') =
        g₀ * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w') *
          PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ w' hw'
      have hw0' : w' = 0 := funext fun j ↦ hw' j (Finset.notMem_empty j)
      refine ⟨1, Subgroup.one_mem _, fun _ _ _ ↦ Commute.one_left _,
        fun _ _ _ ↦ Commute.one_left _, fun A₀ hA₀ ↦ ?_, ?_⟩
      · have h1 : A₀ = 1 := TauCeti.StableGeneralLinearGroup.of_injective n
          ((hA₀.symm.trans (map_one _)).trans (map_one _).symm)
        rw [h1, hw0']
        ext p q
        simp
      · rw [hw0']
        simp
    | @insert k₀ T' hk₀_not ih =>
      intro hi₀_ins w' hw'
      have hi₀_ne : i₀ ≠ k₀ := fun h ↦ hi₀_ins (h ▸ Finset.mem_insert_self k₀ T')
      have hi₀_not : i₀ ∉ T' := fun h ↦ hi₀_ins (Finset.mem_insert_of_mem h)
      let w₁ : Fin n → R := w' - w' k₀ • Pi.single k₀ 1
      have hw₁_supp : ∀ j ∉ T', w₁ j = 0 := fun j hj ↦ by
        by_cases hjk : j = k₀
        · subst hjk
          simp [w₁]
        · have hj_ins : j ∉ insert k₀ T' := by simp [hjk, hj]
          simp [w₁, hw' j hj_ins, Pi.single_eq_of_ne hjk]
      have hw'_decomp : w' = Pi.single k₀ (w' k₀) + w₁ := by
        ext j
        by_cases hjk : j = k₀
        · subst hjk
          simp [w₁]
        · simp [w₁, Pi.single_eq_of_ne hjk]
      obtain ⟨g₁, hg₁, hc_col, hc_row, hmat₁, heq₁⟩ := ih hi₀_not w₁ hw₁_supp
      let t₀ := IndexedSteinbergGroup.gen (Fin.val_injective.ne hi₀_ne) (c * w' k₀)
      have ht₀_mem : t₀ ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R :=
        PaperLib.Algebra.KTheory.SteinbergGroup.gen_mem_lowerIndexSubgroup i₀.isLt k₀.isLt
          (Fin.val_injective.ne hi₀_ne) (c * w' k₀)
      refine ⟨t₀ * g₁, Subgroup.mul_mem _ ht₀_mem hg₁, ?_, ?_, ?_, ?_⟩
      · intro j r hj_ins
        have hjk : j ≠ k₀ := fun h ↦ hj_ins (h ▸ Finset.mem_insert_self k₀ T')
        have hjT : j ∉ T' := fun h ↦ hj_ins (Finset.mem_insert_of_mem h)
        exact (IndexedSteinbergGroup.commute_gen (Fin.val_injective.ne hi₀_ne)
          j.isLt.ne (Fin.val_injective.ne hjk.symm) i₀.isLt.ne _ _).mul_left (hc_col j r hjT)
      · intro k s hk_ne
        exact (IndexedSteinbergGroup.commute_gen (Fin.val_injective.ne hi₀_ne)
          k.isLt.ne' k₀.isLt.ne (Fin.val_injective.ne hk_ne.symm) _ _).mul_left (hc_row k s hk_ne)
      · intro A₀ hA₀
        obtain ⟨A₁, -, hA₁⟩ := exists_elemGL_of_mem_lowerIndex hg₁
        have ht₀_gl : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R t₀ =
            TauCeti.StableGeneralLinearGroup.of R n
              (TauCeti.transvectionUnit hi₀_ne (c * w' k₀)) :=
          PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_gen_of_lt i₀.isLt k₀.isLt
            (Fin.val_injective.ne hi₀_ne) (c * w' k₀)
        have hA₀_eq : A₀ = TauCeti.transvectionUnit hi₀_ne (c * w' k₀) * A₁ :=
          TauCeti.StableGeneralLinearGroup.of_injective n
            (hA₀.symm.trans ((map_mul _ t₀ g₁).trans
              ((congrArg₂ (· * ·) ht₀_gl hA₁).trans (map_mul _ _ _).symm)))
        rw [hA₀_eq, Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single,
          hmat₁ A₁ hA₁]
        have hsingle_vec : Matrix.single i₀ k₀ (c * w' k₀) =
            Matrix.vecMulVec (c • Pi.single i₀ (1 : R)) (Pi.single k₀ (w' k₀)) := by
          ext p q
          by_cases hp : p = i₀
          · by_cases hq : q = k₀
            · subst hp
              subst hq
              simp [Matrix.vecMulVec_apply]
            · subst hp
              simp [Matrix.vecMulVec_apply, Ne.symm hq]
          · simp [Matrix.vecMulVec_apply, Ne.symm hp]
        have hprod0 : Matrix.vecMulVec (c • Pi.single i₀ (1 : R)) (Pi.single k₀ (w' k₀)) *
            Matrix.vecMulVec (c • Pi.single i₀ (1 : R)) w₁ = 0 := by
          ext p q
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hm : m = i₀
          · subst hm
            simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hi₀_ne]
          · simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hm]
        rw [hsingle_vec, add_mul, one_mul, mul_add, mul_one, hprod0, add_zero, add_assoc]
        congr 1
        ext p q
        have hval := congrFun hw'_decomp q
        simp only [Pi.add_apply] at hval
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hval]
        ring
      · have hrow_split : SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w') =
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) *
              SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w₁) := by
          conv_lhs => rw [hw'_decomp]
          rw [ofAdd_add, map_mul, lowerRowHom_single]
        have hstep0 : PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c *
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) =
            t₀ * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) *
              PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c := by
          have hc_eq : ⁅PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c,
              PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀)⁆ = t₀ :=
            IndexedSteinbergGroup.commutatorElement_gen i₀.isLt.ne k₀.isLt.ne'
              (Fin.val_injective.ne hi₀_ne) c (w' k₀)
          rw [← hc_eq, commutatorElement_def]
          group
        have hg₁_comm : g₁ * IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) =
            PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) * g₁ :=
          (hc_row k₀ (w' k₀) hi₀_ne.symm).eq
        rw [hrow_split, ← mul_assoc, hstep0, mul_assoc (t₀ * _), heq₁]
        calc t₀ * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) *
              (g₁ * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w₁) *
                PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c)
            = t₀ * (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) * g₁) *
                PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w₁) *
                PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c := by group
          _ = t₀ * (g₁ * PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀)) *
                PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w₁) *
                PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c := by rw [hg₁_comm]
          _ = t₀ * g₁ * (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen k₀.isLt.ne' (w' k₀) *
                PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w₁)) *
                PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen i₀.isLt.ne c := by group
  let T₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ w j ≠ 0
  have hi₀_not : i₀ ∉ T₀ := by simp [T₀, hw0]
  have hw_supp : ∀ j ∉ T₀, w j = 0 := fun j hj ↦ by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  obtain ⟨g₀, hg₀, hc_col, -, hmat, heq⟩ := hfin T₀ hi₀_not w hw_supp
  have hsingle_smul : c • Pi.single i₀ (1 : R) = Pi.single i₀ c := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  refine ⟨g₀, hg₀, fun j r hwj ↦ hc_col j r (by simp [T₀, hwj]), hmat, ?_⟩
  rw [hsingle_smul, upperColHom_single]
  exact heq

/-- Disjoint-support commutation formula between `upperColHom n R` and `lowerRowHom n R`
(`\label{prop:vas-pc-parabolic}`). -/
theorem upperCol_mul_lowerRow_of_disjoint {n : ℕ} {R : Type} [CommRing R]
    (δ w : Fin n → R) (hdisj : ∀ k : Fin n, δ k = 0 ∨ w k = 0) :
    ∃ g ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R,
      (∀ A : GL (Fin n) R,
        SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R n A →
        A.val = 1 + Matrix.vecMulVec δ w) ∧
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ) *
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) =
      g * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ) := by
  classical
  have hfin : ∀ (S : Finset (Fin n)), (∀ k ∈ S, w k = 0) →
      ∀ δ' : Fin n → R, (∀ i ∉ S, δ' i = 0) →
      ∃ g ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R,
        (∀ A : GL (Fin n) R,
          SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R n A →
          A.val = 1 + Matrix.vecMulVec δ' w) ∧
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ') *
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) =
        g * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
          PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ') := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ δ' hδ'
      have hδ0 : δ' = 0 := funext fun i ↦ hδ' i (Finset.notMem_empty i)
      refine ⟨1, Subgroup.one_mem _, fun A hA ↦ ?_, ?_⟩
      · have h1 : A = 1 := TauCeti.StableGeneralLinearGroup.of_injective n
          ((hA.symm.trans (map_one _)).trans (map_one _).symm)
        rw [h1, hδ0]
        ext p q
        simp
      · rw [hδ0]
        simp
    | @insert i₀ S' hi₀_not ih =>
      intro hwS δ' hδ'
      have hwi₀ : w i₀ = 0 := hwS i₀ (Finset.mem_insert_self i₀ S')
      have hwS' : ∀ k ∈ S', w k = 0 := fun k hk ↦ hwS k (Finset.mem_insert_of_mem hk)
      let δ₁ : Fin n → R := δ' - δ' i₀ • Pi.single i₀ 1
      have hδ₁_supp : ∀ i ∉ S', δ₁ i = 0 := fun i hi ↦ by
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp [δ₁]
        · have hi_ins : i ∉ insert i₀ S' := by simp [hii₀, hi]
          simp [δ₁, hδ' i hi_ins, Pi.single_eq_of_ne hii₀]
      have hδ'_decomp : δ' = δ' i₀ • Pi.single i₀ 1 + δ₁ := by
        ext i
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp [δ₁]
        · simp [δ₁, Pi.single_eq_of_ne hii₀]
      obtain ⟨g₁, hg₁, hmat₁, heq₁⟩ := ih hwS' δ₁ hδ₁_supp
      obtain ⟨g₀, hg₀, hc_col₀, hmat₀, heq₀⟩ :=
        single_col_conj_lowerRow_of_zero i₀ (δ' i₀) w hwi₀
      have hcomm_g₀_δ₁ : Commute g₀
          (PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁)) := by
        rw [PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom_apply]
        have hlist : ∀ (m : ℕ) (f : Fin m → PaperLib.Algebra.KTheory.SteinbergGroup R),
            (∀ k, Commute g₀ (f k)) → Commute g₀ (List.ofFn f).prod := by
          intro m
          induction m with
          | zero => exact fun _ _ ↦ Commute.one_right g₀
          | succ m ihm =>
            intro f hf
            rw [List.ofFn_succ, List.prod_cons]
            exact (hf 0).mul_right (ihm (fun k ↦ f k.succ) fun k ↦ hf k.succ)
        refine hlist n _ fun j ↦ ?_
        by_cases hjS' : j ∈ S'
        · exact hc_col₀ j _ (hwS' j hjS')
        · simp [hδ₁_supp j hjS']
      refine ⟨g₀ * g₁, Subgroup.mul_mem _ hg₀ hg₁, ?_, ?_⟩
      · intro A hA
        obtain ⟨A₀, -, hA₀⟩ := exists_elemGL_of_mem_lowerIndex hg₀
        obtain ⟨A₁, -, hA₁⟩ := exists_elemGL_of_mem_lowerIndex hg₁
        have hA_eq : A = A₀ * A₁ := TauCeti.StableGeneralLinearGroup.of_injective n
          (hA.symm.trans ((map_mul _ g₀ g₁).trans
            ((congrArg₂ (· * ·) hA₀ hA₁).trans (map_mul _ _ _).symm)))
        have hw_dot : w ⬝ᵥ δ₁ = 0 := by
          rw [dotProduct]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkS' : k ∈ S'
          · simp [hwS' k hkS']
          · simp [hδ₁_supp k hkS']
        rw [hA_eq, Units.val_mul, hmat₀ A₀ hA₀, hmat₁ A₁ hA₁, add_mul, one_mul,
          mul_add, mul_one, vecMulVec_mul_zero _ _ w hw_dot, add_zero, add_assoc]
        congr 1
        ext p q
        have hv := congrFun hδ'_decomp p
        simp only [Pi.add_apply] at hv
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, hv]
        ring
      · have hcol_split : SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ') =
            PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁) *
              PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1)) := by
          conv_lhs => rw [hδ'_decomp, add_comm]
          rw [ofAdd_add, map_mul]
        rw [hcol_split, mul_assoc _ _ (SteinbergGroup.lowerRowHom n R _), heq₀]
        calc PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁) *
              (g₀ * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
                PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                  (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1)))
            = (SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁) * g₀) *
                PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
                PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                  (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1)) := by group
          _ = (g₀ * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁)) *
                PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
                PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                  (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1)) := by rw [hcomm_g₀_δ₁.symm.eq]
          _ = g₀ * (SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁) *
                PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w)) *
                PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                  (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1)) := by group
          _ = g₀ * (g₁ * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
                PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁)) *
                PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                  (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1)) := by rw [heq₁]
          _ = (g₀ * g₁) * SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
                (PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ₁) *
                  PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R
                    (Multiplicative.ofAdd (δ' i₀ • Pi.single i₀ 1))) := by group
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ δ i ≠ 0
  have hwS₀ : ∀ k ∈ S₀, w k = 0 := fun k hk ↦
    (hdisj k).resolve_left (Finset.mem_filter.mp hk).2
  have hδS₀ : ∀ i ∉ S₀, δ i = 0 := fun i hi ↦ by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  exact hfin S₀ hwS₀ δ hδS₀

/-- Raw lower-parabolic coset `QuotientGroup.mk (lowerRowHom w * upperColHom u)` in
`lowerIndexSubgroup (n + 1) R ⧸ Q_n` (`\label{def:vas-pc-coset}`). -/
@[expose] def rawParabolicCoset (n : ℕ) {R : Type} [Ring R] (w u : Fin n → R) :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R ⧸
      (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R ⊔
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R).subgroupOf
        (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) :=
  QuotientGroup.mk
    ⟨PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u),
      Subgroup.mul_mem _ (lowerRow_mem_lowerSucc w) (upperCol_mem_lowerSucc u)⟩

/-- Left `lowerIndexSubgroup n R` action on `rawParabolicCoset` (`\label{prop:vas-pc-coset}`). -/
theorem smul_lower_rawParabolicCoset {n : ℕ} {R : Type} [Ring R]
    {g : SteinbergGroup R} (hg : g ∈ SteinbergGroup.lowerIndexSubgroup n R)
    {A : GL (Fin n) R}
    (hA : SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R n A)
    (w u : Fin n → R) :
    (⟨g, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n) hg⟩ :
        SteinbergGroup.lowerIndexSubgroup (n + 1) R) • rawParabolicCoset n w u =
      rawParabolicCoset n (Matrix.vecMul w (A⁻¹).val) (A.val *ᵥ u) := by
  change QuotientGroup.mk
      (⟨g * (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u)), _⟩ :
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) =
    QuotientGroup.mk _
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change (g * (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u)))⁻¹ *
      (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R
          (Multiplicative.ofAdd (Matrix.vecMul w (A⁻¹).val)) *
        SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (A.val *ᵥ u))) ∈
    SteinbergGroup.lowerIndexSubgroup n R ⊔ SteinbergGroup.lowerRowSubgroup n R
  rw [← conj_lowerRow_eq hg hA w, ← conj_upperCol_eq hg hA u]
  have hsimp : (g * (SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u)))⁻¹ *
      (g * PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) * g⁻¹ *
        (g * SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u) * g⁻¹)) = g⁻¹ := by
    group
  rw [hsimp]
  exact Subgroup.mem_sup_left (Subgroup.inv_mem _ hg)

/-- Explicit standard-basis formula for `lastBasisVec n R` (`\label{prop:vas-pc-parabolic}`). -/
theorem lastBasisVec_eq_single (n : ℕ) (R : Type) [Zero R] [One R] :
    lastBasisVec n R = Pi.single (Fin.last n) (1 : R) :=
  rfl

/-- Over `[Ring.HasStableRange 2 R]` with `3 ≤ n`, `rawParabolicCoset n w u` depends on `w` only
through `w ⬝ᵥ u` whenever `u` is unimodular (`\label{prop:vas-pc-coset}`). -/
theorem rawParabolicCoset_eq_of_dotProduct {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) {u : Fin n → R} (hu : Module.IsUnimodular R u)
    {w₁ w₂ : Fin n → R} (hw : w₁ ⬝ᵥ u = w₂ ⬝ᵥ u) :
    rawParabolicCoset n w₁ u = rawParabolicCoset n w₂ u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨A, hA_elem, hAu⟩ := exists_elementary_mulVec_eq_lastBasisVec hm hu
  obtain ⟨g, hg, hA_gl⟩ := exists_lowerIndex_of_elemGL hA_elem
  let gSub : PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (m + 1 + 1) R :=
    ⟨g, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ (m + 1)) hg⟩
  suffices hsmul : gSub • rawParabolicCoset (m + 1) w₁ u =
      gSub • rawParabolicCoset (m + 1) w₂ u from
    MulAction.injective gSub hsmul
  rw [smul_lower_rawParabolicCoset hg hA_gl w₁ u, smul_lower_rawParabolicCoset hg hA_gl w₂ u, hAu]
  let w₁' := Matrix.vecMul w₁ (A⁻¹).val
  let w₂' := Matrix.vecMul w₂ (A⁻¹).val
  let c : Fin (m + 1) → R := w₂' - w₁'
  have hdot_inv : ∀ w : Fin (m + 1) → R,
      Matrix.vecMul w (A⁻¹).val ⬝ᵥ (A.val *ᵥ u) = w ⬝ᵥ u := fun w ↦ by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  have hc_last : c (Fin.last m) = 0 := by
    have hd1 : w₁' ⬝ᵥ lastBasisVec m R = w₁ ⬝ᵥ u := by
      rw [← hAu]
      exact hdot_inv w₁
    have hd2 : w₂' ⬝ᵥ lastBasisVec m R = w₂ ⬝ᵥ u := by
      rw [← hAu]
      exact hdot_inv w₂
    have heq_l : w₁' (Fin.last m) = w₂' (Fin.last m) := by
      have h1 : w₁' ⬝ᵥ lastBasisVec m R = w₁' (Fin.last m) := by
        rw [lastBasisVec_eq_single]
        simp
      have h2 : w₂' ⬝ᵥ lastBasisVec m R = w₂' (Fin.last m) := by
        rw [lastBasisVec_eq_single]
        simp
      exact h1.symm.trans (hd1.trans (hw.trans (hd2.symm.trans h2)))
    simp [c, heq_l]
  dsimp only [rawParabolicCoset]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  change (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom (m + 1) R (Multiplicative.ofAdd w₁') *
      SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd (lastBasisVec m R)))⁻¹ *
    (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom (m + 1) R (Multiplicative.ofAdd w₂') *
      SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd (lastBasisVec m R))) ∈
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (m + 1) R ⊔
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup (m + 1) R
  have hw₂_eq : w₂' = w₁' + c := by simp [c]
  have hrew : (SteinbergGroup.lowerRowHom (m + 1) R (Multiplicative.ofAdd w₁') *
      SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd (lastBasisVec m R)))⁻¹ *
    (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom (m + 1) R (Multiplicative.ofAdd w₂') *
      SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd (lastBasisVec m R))) =
    PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R
        (Multiplicative.ofAdd ((-1 : R) • Pi.single (Fin.last m) (1 : R))) *
      PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom (m + 1) R (Multiplicative.ofAdd c) *
      SteinbergGroup.upperColHom (m + 1) R (Multiplicative.ofAdd (lastBasisVec m R)) := by
    have hinv_col : (PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R
        (Multiplicative.ofAdd (lastBasisVec m R)))⁻¹ =
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R
          (Multiplicative.ofAdd ((-1 : R) • Pi.single (Fin.last m) (1 : R))) := by
      rw [← map_inv, ← ofAdd_neg, lastBasisVec_eq_single]
      congr 2
      ext k
      simp
    rw [hw₂_eq, ofAdd_add, map_mul, _root_.mul_inv_rev, hinv_col]
    group
  rw [hrew]
  obtain ⟨g₀, hg₀, -, -, heq₀⟩ :=
    single_col_conj_lowerRow_of_zero (Fin.last m) (-1 : R) c hc_last
  rw [heq₀]
  have hcancel : PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R
        (Multiplicative.ofAdd ((-1 : R) • Pi.single (Fin.last m) (1 : R))) *
      PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom (m + 1) R
        (Multiplicative.ofAdd (lastBasisVec m R)) = 1 := by
    rw [← map_mul, ← ofAdd_add]
    have h0 : (-1 : R) • Pi.single (Fin.last m) (1 : R) + lastBasisVec m R = 0 := by
      rw [lastBasisVec_eq_single]
      ext k
      simp
    rw [h0, ofAdd_zero, map_one]
  rw [mul_assoc (g₀ * _), hcancel, mul_one]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg₀)
    (Subgroup.mem_sup_right (SteinbergGroup.range_lowerRowHom (m + 1) R ▸ ⟨_, rfl⟩))

/-- Triviality of `rawParabolicCoset n 0 0` (`\label{def:vas-pc-coset}`). -/
@[simp]
theorem rawParabolicCoset_zero_zero (n : ℕ) {R : Type} [Ring R] :
    rawParabolicCoset n (0 : Fin n → R) 0 = QuotientGroup.mk 1 := by
  dsimp only [rawParabolicCoset]
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  simp

/-- Canonical lower-parabolic coset attached to a unimodular column `u : Fin n → R` and bottom
scalar `d : R` (`\label{def:vas-pc-coset}`). -/
@[expose] def goodParabolicCoset (n : ℕ) {R : Type} [CommRing R] (u : Fin n → R)
    (hu : Module.IsUnimodular R u) (d : R) :
    PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R ⧸
      (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R ⊔
        PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R).subgroupOf
        (PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) :=
  rawParabolicCoset n ((d - 1) • (isUnimodular_pi_iff_dot.mp hu).choose) u

/-- Explicit unfolding equation for `goodParabolicCoset` (`\label{def:vas-pc-coset}`). -/
theorem goodParabolicCoset_def (n : ℕ) {R : Type} [CommRing R] (u : Fin n → R)
    (hu : Module.IsUnimodular R u) (d : R) :
    goodParabolicCoset n u hu d =
      rawParabolicCoset n ((d - 1) • (isUnimodular_pi_iff_dot.mp hu).choose) u :=
  rfl

/-- Normalization of `goodParabolicCoset n u hu 1` (`\label{def:vas-pc-coset}`). -/
@[simp]
theorem goodParabolicCoset_one (n : ℕ) {R : Type} [CommRing R] (u : Fin n → R)
    (hu : Module.IsUnimodular R u) :
    goodParabolicCoset n u hu 1 = rawParabolicCoset n 0 u := by
  rw [goodParabolicCoset_def, sub_self, zero_smul]

/-- Any row vector `w` satisfying `w ⬝ᵥ u = d - 1` represents `goodParabolicCoset n u hu d`
(`\label{prop:vas-pc-coset}`). -/
theorem rawParabolicCoset_eq_good {n : ℕ} {R : Type} [CommRing R] [Ring.HasStableRange 2 R]
    (hn : 3 ≤ n) {u : Fin n → R} (hu : Module.IsUnimodular R u) {d : R} {w : Fin n → R}
    (hw : w ⬝ᵥ u = d - 1) :
    rawParabolicCoset n w u = goodParabolicCoset n u hu d := by
  dsimp only [goodParabolicCoset]
  refine rawParabolicCoset_eq_of_dotProduct hn hu ?_
  rw [smul_dotProduct, (isUnimodular_pi_iff_dot.mp hu).choose_spec, smul_eq_mul, mul_one, hw]

/-- Proof-irrelevance and vector-equality congruence for `goodParabolicCoset`
(`\label{prop:vas-pc-coset}`). -/
theorem goodParabolicCoset_congr {n : ℕ} {R : Type} [CommRing R]
    {u₁ u₂ : Fin n → R} (h : u₁ = u₂)
    (hu₁ : Module.IsUnimodular R u₁) (hu₂ : Module.IsUnimodular R u₂) (d : R) :
    goodParabolicCoset n u₁ hu₁ d = goodParabolicCoset n u₂ hu₂ d := by
  subst h
  rfl

/-- `S_n`-equivariance of `goodParabolicCoset` (`\label{prop:vas-pc-coset}`). -/
theorem smul_lower_goodParabolicCoset {n : ℕ} {R : Type} [CommRing R] [Ring.HasStableRange 2 R]
    (hn : 3 ≤ n) {g : PaperLib.Algebra.KTheory.SteinbergGroup R}
    (hg : g ∈ PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R)
    {A : GL (Fin n) R}
    (hA : SteinbergGroup.toStableGL R g = TauCeti.StableGeneralLinearGroup.of R n A)
    {u u' : Fin n → R} (hu : Module.IsUnimodular R u) (hu' : Module.IsUnimodular R u')
    (hu_eq : A.val *ᵥ u = u') (d : R) :
    (⟨g, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n) hg⟩ :
        SteinbergGroup.lowerIndexSubgroup (n + 1) R) • goodParabolicCoset n u hu d =
      goodParabolicCoset n u' hu' d := by
  let b := (isUnimodular_pi_iff_dot.mp hu).choose
  have hb : b ⬝ᵥ u = 1 := (isUnimodular_pi_iff_dot.mp hu).choose_spec
  dsimp only [goodParabolicCoset]
  rw [smul_lower_rawParabolicCoset hg hA, hu_eq]
  refine rawParabolicCoset_eq_good hn hu' ?_
  rw [← hu_eq, Matrix.smul_vecMul, smul_dotProduct, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, hb, smul_eq_mul, mul_one]

/-- Disjoint-dual-slot `upperColHom` action on `goodParabolicCoset`
(`\label{prop:vas-pc-coset}`). -/
theorem smul_upperCol_disjoint_goodParabolicCoset {n : ℕ} {R : Type} [CommRing R]
    [Ring.HasStableRange 2 R] (hn : 3 ≤ n) {u u' b δ : Fin n → R}
    (hb : b ⬝ᵥ u = 1) (hdisj : ∀ k : Fin n, δ k = 0 ∨ b k = 0) (d : R)
    (hu : Module.IsUnimodular R u) (hu' : Module.IsUnimodular R u')
    (hu'_eq : u + d • δ = u') :
    (⟨SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ), upperCol_mem_lowerSucc δ⟩ :
        SteinbergGroup.lowerIndexSubgroup (n + 1) R) • goodParabolicCoset n u hu d =
      goodParabolicCoset n u' hu' d := by
  have hbδ : b ⬝ᵥ δ = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases hdisj k with h0 | h0
    · simp [h0]
    · simp [h0]
  let w : Fin n → R := (d - 1) • b
  have hdisj_w : ∀ k : Fin n, δ k = 0 ∨ w k = 0 := fun k ↦
    (hdisj k).imp id fun hbk ↦ by simp [w, hbk]
  have hw_dot : w ⬝ᵥ u = d - 1 := by
    dsimp only [w]
    rw [smul_dotProduct, hb, smul_eq_mul, mul_one]
  rw [← rawParabolicCoset_eq_good hn hu hw_dot]
  obtain ⟨g, hg, hmat, heq⟩ := upperCol_mul_lowerRow_of_disjoint δ w hdisj_w
  obtain ⟨A, -, hA⟩ := exists_elemGL_of_mem_lowerIndex hg
  have hA_mat : A.val = 1 + Matrix.vecMulVec δ w := hmat A hA
  have hwδ : w ⬝ᵥ δ = 0 := by
    dsimp only [w]
    rw [smul_dotProduct, hbδ, smul_zero]
  have hA_inv : (A⁻¹).val = 1 - Matrix.vecMulVec δ w := by
    have hmul : A.val * (1 - Matrix.vecMulVec δ w) = 1 := by
      rw [hA_mat, mul_sub, mul_one, add_mul, one_mul, vecMulVec_mul_zero δ δ w hwδ, add_zero,
        add_sub_cancel_right]
    calc (A⁻¹).val = (A⁻¹).val * (A.val * (1 - Matrix.vecMulVec δ w)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((A⁻¹).val * A.val) * (1 - Matrix.vecMulVec δ w) := by rw [Matrix.mul_assoc]
      _ = 1 - Matrix.vecMulVec δ w := by rw [Units.inv_mul, Matrix.one_mul]
  have hw_fix : Matrix.vecMul w (A⁻¹).val = w := by
    rw [hA_inv]
    ext j
    rw [Matrix.vecMul, dotProduct]
    have hsum : (∑ i : Fin n, w i * ((1 - Matrix.vecMulVec δ w) i j)) =
        w j - (w ⬝ᵥ δ) * w j := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, mul_sub,
        Finset.sum_sub_distrib, dotProduct]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · exact fun i _ hi ↦ by simp [hi]
        · exact fun hj ↦ absurd (Finset.mem_univ _) hj
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    rw [hsum, hwδ, zero_mul, sub_zero]
  have hu_act : A.val *ᵥ (δ + u) = u' := by
    rw [← hu'_eq, hA_mat]
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ j : Fin n, (1 + Matrix.vecMulVec δ w) i j * (δ + u) j) =
        (δ i + u i) + δ i * (w ⬝ᵥ δ + w ⬝ᵥ u) := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        congr 1
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · exact fun j _ hj ↦ by simp [hj.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ _) hi
    rw [hsum, hwδ, hw_dot, zero_add]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstep : (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ),
        upperCol_mem_lowerSucc δ⟩ : SteinbergGroup.lowerIndexSubgroup (n + 1) R) •
      rawParabolicCoset n w u =
      (⟨g, PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup_mono R (Nat.le_succ n) hg⟩ :
        SteinbergGroup.lowerIndexSubgroup (n + 1) R) • rawParabolicCoset n w (δ + u) := by
    change QuotientGroup.mk
        (⟨PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ) *
          (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
            PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u)), _⟩ :
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R) =
      QuotientGroup.mk
        (⟨g * (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
          SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (δ + u))), _⟩ :
          PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup (n + 1) R)
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    change PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd δ) *
        (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
          PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd u)) =
      g * (PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom n R (Multiplicative.ofAdd w) *
        PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom n R (Multiplicative.ofAdd (δ + u)))
    rw [ofAdd_add, map_mul, ← mul_assoc, heq]
    group
  rw [hstep, smul_lower_rawParabolicCoset hg hA w (δ + u), hw_fix, hu_act]
  refine rawParabolicCoset_eq_good hn hu' ?_
  rw [← hu'_eq]
  dsimp only [w]
  rw [smul_dotProduct, dotProduct_add, dotProduct_smul, hb, hbδ, smul_zero, add_zero,
    smul_eq_mul, mul_one]

/-! ### 3. Concrete Ground Producers over `PUnit` and `ℤ` -/

/-- Closed `0`-binder ground witness exercising `hopfTransgression`, `rawParabolicCoset`, and
`goodParabolicCoset` (`\label{prop:vas-pc-ground}`). -/
theorem ground_vaserstein_parabolic :
    Function.Surjective
      (hopfTransgression (MonoidHom.id PUnit.{1}) Function.surjective_id
        (fun _ _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦ rfl)) ∧
      rawParabolicCoset 3 (0 : Fin 3 → ℤ) (Pi.single 0 (1 : ℤ)) =
        goodParabolicCoset 3 (Pi.single 0 (1 : ℤ))
          (isUnimodular_pi_iff_dot.mpr ⟨Pi.single 0 1, by simp⟩) (1 : ℤ) := by
  refine ⟨surjective_hopf_transgression _ Function.surjective_id _
    (Subsingleton.elim _ _), ?_⟩
  have _ : Ring.HasStableRange 2 ℤ := hasStableRange_two_of_isDedekindDomain ℤ
  exact rawParabolicCoset_eq_good (le_refl 3) _ (by simp)

end PaperLib.Algebra.KTheory.VasersteinStability.ParabolicCoset
