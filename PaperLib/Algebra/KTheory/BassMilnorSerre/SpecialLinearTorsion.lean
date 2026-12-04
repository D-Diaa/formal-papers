/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

import PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction
import PaperLib.Algebra.KTheory.BassMilnorSerre.WhiteheadMennicke
import PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion
import PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology

/-!
# Degree-Two Special Linear Homology Torsion and Elementary Finite-Index Descent

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
the degree-`2` integral group homology torsion bridge between the inhomogeneous bar homology carrier
`BarHomGroup`, Mathlib's `groupHomology (Rep.trivial ℤ G ℤ) 2`, and
arithmetic `SL_N(𝓞 F₀)` subgroups:

1. **Inhomogeneous Bar-to-`groupHomology` Equivalence (`barHomEquivGroupH2`,
   `mem_torsion_groupH2_iff_barHom`)**:
   identifies `barEdgeBdry` and `barFaceBdry` with
   `groupHomology.d₂₁` and `groupHomology.d₃₂` on `Rep.trivial ℤ G ℤ`, constructing the canonical
   additive equivalence `BarHomGroup G ≃+ groupHomology (Rep.trivial ℤ G ℤ) 2` and preserving
   torsion membership.
2. **Unit-Conjugation Triviality and Finite Index of `elemSubgroup N (𝓞 F₀)` (`4 ≤ N`,
   `hasBassStab_ringOfIntegers`, `finiteIndex_elemSubgroup_numberField`)**:
   combines `DedekindRowReduction`, `WhiteheadMennicke`, `ArithmeticHomology` (`q = 1`), and
   `PadicCokerDescent` via slot-`3` diagonal commutation on `slPairEmbed` to construct a
   surjective group homomorphism `GL_N(𝓞 F₀) ↠ SL_N(𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)` and deduce
   finiteness of `SL_N(𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)`.
3. **Two-Step Finite-Index Torsion Transfer to `H_2(SL_N(𝓞 F₀), ℤ)` and Torsion Cardinality Cap
   (`specialLinear_groupH2_torsion_of_congElem`,
   `finite_and_log_le_of_surjective_torsion_source`)**:
   transfers degree-`2` torsionness from `(pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))`
   up to `elemSubgroup N (𝓞 F₀)` and `SL_N(𝓞 F₀)` (`4 ≤ N`), and proves that any group receiving a
   surjection from a pure-torsion group with finite torsion subgroup is finite of cardinality at
   most `Nat.card (addTorsionSubgroup M)`.
-/

public noncomputable section

open CategoryTheory IsDedekindDomain Matrix NumberField
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped BigOperators commutatorElement NumberField TensorProduct

namespace PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearTorsion

universe u

/-! ### 1. Exact Isomorphism `BarHomGroup G ≃+ groupHomology (Rep.trivial ℤ G ℤ) 2` -/

/-- Canonical additive isomorphism identifying `BarHomGroup G` with Mathlib's
degree-two integral group homology `groupHomology (Rep.trivial ℤ G ℤ) 2`
(`\label{def:bms-slt-bar-equiv}`). -/
@[expose]
def barHomEquivGroupH2 (G : Type) [Group G] :
    BarHomGroup G ≃+ groupHomology (Rep.trivial ℤ G ℤ) 2 := by
  have hd21 : (groupHomology.d₂₁ (Rep.trivial ℤ G ℤ)).hom.toAddMonoidHom = barEdgeBdry G := by
    refine Finsupp.addHom_ext' fun p ↦ AddMonoidHom.ext_int ?_
    change (groupHomology.d₂₁ (Rep.trivial ℤ G ℤ)).hom (Finsupp.single p (1 : ℤ)) =
      barEdgeBdry G (Finsupp.single p 1)
    have hd : groupHomology.d₂₁ (Rep.trivial ℤ G ℤ) (Finsupp.single p (1 : ℤ)) =
        Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1 := by
      simpa only [Representation.trivial_apply] using
        groupHomology.d₂₁_single (A := Rep.trivial ℤ G ℤ) p (1 : ℤ)
    have hb : barEdgeBdry G (Finsupp.single p 1) =
        Finsupp.single p.2 1 - Finsupp.single (p.1 * p.2) 1 + Finsupp.single p.1 1 := by
      change (Finsupp.linearCombination ℤ fun q : G × G ↦
        Finsupp.single q.2 (1 : ℤ) - Finsupp.single (q.1 * q.2) 1 +
          Finsupp.single q.1 1) (Finsupp.single p 1) = _
      simp only [Finsupp.linearCombination_single, one_smul]
    exact hd.trans hb.symm
  have hd32 : (groupHomology.d₃₂ (Rep.trivial ℤ G ℤ)).hom.toAddMonoidHom = barFaceBdry G := by
    refine Finsupp.addHom_ext' fun t ↦ AddMonoidHom.ext_int ?_
    change (groupHomology.d₃₂ (Rep.trivial ℤ G ℤ)).hom (Finsupp.single t (1 : ℤ)) =
      barFaceBdry G (Finsupp.single t 1)
    have hd : groupHomology.d₃₂ (Rep.trivial ℤ G ℤ) (Finsupp.single t (1 : ℤ)) =
        Finsupp.single (t.2.1, t.2.2) 1 - Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
          Finsupp.single (t.1, t.2.1 * t.2.2) 1 - Finsupp.single (t.1, t.2.1) 1 := by
      simpa only [Representation.trivial_apply] using
        groupHomology.d₃₂_single (A := Rep.trivial ℤ G ℤ) t (1 : ℤ)
    have hb : barFaceBdry G (Finsupp.single t 1) =
        Finsupp.single (t.2.1, t.2.2) 1 - Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
          Finsupp.single (t.1, t.2.1 * t.2.2) 1 - Finsupp.single (t.1, t.2.1) 1 := by
      change (Finsupp.linearCombination ℤ fun u : G × G × G ↦
        Finsupp.single (u.2.1, u.2.2) (1 : ℤ) - Finsupp.single (u.1 * u.2.1, u.2.2) 1 +
          Finsupp.single (u.1, u.2.1 * u.2.2) 1 -
          Finsupp.single (u.1, u.2.1) 1) (Finsupp.single t 1) = _
      simp only [Finsupp.linearCombination_single, one_smul]
    exact hd.trans hb.symm
  have h_cyc : ∀ x : (G × G) →₀ ℤ,
      x ∈ groupHomology.cycles₂ (Rep.trivial ℤ G ℤ) ↔ x ∈ (barEdgeBdry G).ker := fun x ↦ by
    change (groupHomology.d₂₁ (Rep.trivial ℤ G ℤ)).hom x = 0 ↔ barEdgeBdry G x = 0
    exact Iff.of_eq (congrArg (· = 0) (DFunLike.congr_fun hd21 x))
  have h_bdry : ∀ x : (G × G) →₀ ℤ,
      x ∈ groupHomology.boundaries₂ (Rep.trivial ℤ G ℤ) ↔ x ∈ (barFaceBdry G).range := fun x ↦ by
    change (∃ w, (groupHomology.d₃₂ (Rep.trivial ℤ G ℤ)).hom w = x) ↔ ∃ w, barFaceBdry G w = x
    exact exists_congr fun w ↦ Iff.of_eq (congrArg (· = x) (DFunLike.congr_fun hd32 w))
  let cycleHom : (barEdgeBdry G).ker →+ groupHomology (Rep.trivial ℤ G ℤ) 2 :=
    { toFun := fun z ↦
        (groupHomology.H2π (Rep.trivial ℤ G ℤ)).hom ⟨z.1, (h_cyc z.1).mpr z.2⟩
      map_zero' := by
        have hz0 :
            (⟨(0 : (barEdgeBdry G).ker).1, (h_cyc (0 : (barEdgeBdry G).ker).1).mpr
              (0 : (barEdgeBdry G).ker).2⟩ :
              groupHomology.cycles₂ (Rep.trivial ℤ G ℤ)) = 0 :=
          Subtype.ext rfl
        rw [hz0]
        exact map_zero (groupHomology.H2π (Rep.trivial ℤ G ℤ)).hom
      map_add' := fun x y ↦ by
        have hxy :
            (⟨(x + y).1, (h_cyc (x + y).1).mpr (x + y).2⟩ :
              groupHomology.cycles₂ (Rep.trivial ℤ G ℤ)) =
            ⟨x.1, (h_cyc x.1).mpr x.2⟩ + ⟨y.1, (h_cyc y.1).mpr y.2⟩ :=
          Subtype.ext rfl
        rw [hxy]
        exact map_add (groupHomology.H2π (Rep.trivial ℤ G ℤ)).hom _ _ }
  let B := (barFaceBdry G).range.comap (barEdgeBdry G).ker.subtype
  have hle : B ≤ cycleHom.ker := by
    intro z hz
    rw [AddMonoidHom.mem_ker]
    change groupHomology.H2π (Rep.trivial ℤ G ℤ) ⟨z.1, (h_cyc z.1).mpr z.2⟩ = 0
    rw [groupHomology.H2π_eq_zero_iff]
    exact (h_bdry z.1).mpr hz
  let fwd0 : ((barEdgeBdry G).ker ⧸ B) →+ groupHomology (Rep.trivial ℤ G ℤ) 2 :=
    QuotientAddGroup.lift B cycleHom hle
  have hinj0 : Function.Injective fwd0 := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective B q
    rw [AddMonoidHom.mem_ker] at hq
    change groupHomology.H2π (Rep.trivial ℤ G ℤ) ⟨z.1, (h_cyc z.1).mpr z.2⟩ = 0 at hq
    rw [groupHomology.H2π_eq_zero_iff] at hq
    rw [AddSubgroup.mem_bot, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact (h_bdry z.1).mp hq
  have hsurj0 : Function.Surjective fwd0 := fun c ↦
    groupHomology.H2_induction_on c fun x ↦
      ⟨QuotientAddGroup.mk' B ⟨x.1, (h_cyc x.1).mp x.2⟩, rfl⟩
  let eUnfold : BarHomGroup G ≃+ ((barEdgeBdry G).ker ⧸ B) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact eUnfold.trans (AddEquiv.ofBijective fwd0 ⟨hinj0, hsurj0⟩)

/-- Equivalence of torsion membership across `barHomEquivGroupH2 G`
(`\label{def:bms-slt-bar-equiv}`). -/
theorem mem_torsion_groupH2_iff_barHom (G : Type) [Group G] (c : BarHomGroup G) :
    barHomEquivGroupH2 G c ∈ addTorsionSubgroup (groupHomology (Rep.trivial ℤ G ℤ) 2) ↔
      c ∈ addTorsionSubgroup (BarHomGroup G) := by
  rw [mem_addTorsionSubgroup_iff, mem_addTorsionSubgroup_iff]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [← map_nsmul (barHomEquivGroupH2 G)]
  exact ⟨fun h ↦ (barHomEquivGroupH2 G).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-! ### 2. Unit-Conjugation Triviality and Finite Index of `elemSubgroup N (𝓞 F₀)` (`4 ≤ N`) -/

/-- Unconditional Bass stable-range `≤ 2` witness `HasBassStab (𝓞 F₀)` over every number field
`F₀ : Type u`, supplied by `DedekindRowReduction.bass_stable_two`
(`\label{thm:bms-slt-elem-index}`). -/
theorem hasBassStab_ringOfIntegers (F₀ : Type u) [Field F₀] [NumberField F₀] :
    HasBassStab (𝓞 F₀) :=
  DedekindRowReduction.bass_stable_two (𝓞 F₀)

private def diagUnitAt {N : ℕ} {R : Type*} [CommRing R] (k : Fin N) (u : Rˣ) :
    GL (Fin N) R where
  val := Matrix.diagonal (Function.update (1 : Fin N → R) k (u : R))
  inv := Matrix.diagonal (Function.update (1 : Fin N → R) k ((u⁻¹ : Rˣ) : R))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hik : i = k
      · subst hik
        simp [Units.mul_inv]
      · simp [Function.update_of_ne hik]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      by_cases hik : i = k
      · subst hik
        simp [Units.inv_mul]
      · simp [Function.update_of_ne hik]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private theorem det_diagUnitAt {N : ℕ} {R : Type*} [CommRing R] (k : Fin N) (u : Rˣ) :
    GeneralLinearGroup.det (diagUnitAt k u) = u := by
  apply Units.ext
  change (Matrix.diagonal (Function.update (1 : Fin N → R) k (u : R))).det = (u : R)
  rw [Matrix.det_diagonal, Finset.prod_eq_single k]
  · simp
  · intro i _ hik
    simp [Function.update_of_ne hik]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

private def slConjByGL {N : ℕ} {R : Type*} [CommRing R] (g : GL (Fin N) R) :
    Matrix.SpecialLinearGroup (Fin N) R →* Matrix.SpecialLinearGroup (Fin N) R where
  toFun s :=
    ⟨g.1 * s.1 * (g⁻¹).1, by
      rw [Matrix.det_mul, Matrix.det_mul, s.2, mul_one, ← Matrix.det_mul]
      change (g * g⁻¹).1.det = 1
      rw [mul_inv_cancel]
      exact Matrix.det_one⟩
  map_one' := by
    apply Subtype.ext
    change g.1 * 1 * (g⁻¹).1 = 1
    rw [mul_one]
    exact congrArg Units.val (mul_inv_cancel g)
  map_mul' a b := by
    apply Subtype.ext
    change g.1 * (a.1 * b.1) * (g⁻¹).1 = (g.1 * a.1 * (g⁻¹).1) * (g.1 * b.1 * (g⁻¹).1)
    have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Units.val (inv_mul_cancel g)
    calc g.1 * (a.1 * b.1) * (g⁻¹).1
        = g.1 * a.1 * 1 * b.1 * (g⁻¹).1 := by simp [mul_assoc]
      _ = g.1 * a.1 * ((g⁻¹).1 * g.1) * b.1 * (g⁻¹).1 := by rw [hinv]
      _ = (g.1 * a.1 * (g⁻¹).1) * (g.1 * b.1 * (g⁻¹).1) := by simp [mul_assoc]

private theorem diagUnit_conj_mem_elemSubgroup {N : ℕ} {R : Type*} [CommRing R]
    (k : Fin N) (u : Rˣ) {e : Matrix.SpecialLinearGroup (Fin N) R}
    (he : e ∈ elemSubgroup N R) :
    slConjByGL (diagUnitAt k u) e ∈ elemSubgroup N R := by
  let H : Subgroup (Matrix.SpecialLinearGroup (Fin N) R) :=
    (elemSubgroup N R).comap (slConjByGL (diagUnitAt k u))
  suffices hle : elemSubgroup N R ≤ H from hle he
  intro x hx
  rcases mem_elemSubgroup.mp hx with ⟨w, rfl⟩
  refine PresentedGroup.generated_by _ (H.comap (steinbergToSpecial N R)) (fun gen ↦ ?_) w
  change slConjByGL (diagUnitAt k u) (steinbergToSpecial N R (PresentedGroup.of gen)) ∈
    elemSubgroup N R
  let d : Fin N → R := Function.update (1 : Fin N → R) k (u : R)
  let dInv : Fin N → R := Function.update (1 : Fin N → R) k ((u⁻¹ : Rˣ) : R)
  have hd_mul : ∀ i : Fin N, d i * dInv i = 1 := fun i ↦ by
    by_cases hik : i = k
    · subst hik
      simp [d, dInv, Units.mul_inv]
    · simp [d, dInv, Function.update_of_ne hik]
  refine mem_elemSubgroup.mpr
    ⟨steinbergGenOf N R gen.neIdx (d gen.row * gen.val * dInv gen.col), ?_⟩
  apply Subtype.ext
  symm
  rw [steinbergToSpecial_gen]
  change Matrix.diagonal d * (steinbergToSpecial N R (steinbergGenOf N R gen.neIdx gen.val)).1 *
    Matrix.diagonal dInv = Matrix.transvection gen.row gen.col (d gen.row * gen.val * dInv gen.col)
  rw [steinbergToSpecial_gen]
  dsimp only [Matrix.transvection]
  rw [mul_add, add_mul, mul_one (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal (fun i ↦ d i * dInv i) = (1 : Matrix (Fin N) (Fin N) R) := by
    simp [hd_mul]
  rw [hdiag1]
  refine congrArg (1 + ·) ?_
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : gen.row = a
  · subst ha
    by_cases hb : gen.col = b
    · subst hb
      simp [mul_assoc]
    · simp [Matrix.single_apply_of_ne, hb]
  · simp [Matrix.single_apply_of_ne, ha]

private theorem diagThree_conj_slPairEmbed {N : ℕ} {R : Type*} [CommRing R]
    (hN : 4 ≤ N) (u : Rˣ) (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    slConjByGL (diagUnitAt ⟨3, by omega⟩ u) (slPairEmbed (by omega : 2 ≤ N) R A) =
      slPairEmbed (by omega : 2 ≤ N) R A := by
  apply Subtype.ext
  let e : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ N)))
  let k3 : Fin N := ⟨3, by omega⟩
  let d : Fin N → R := Function.update (1 : Fin N → R) k3 (u : R)
  let dInv : Fin N → R := Function.update (1 : Fin N → R) k3 ((u⁻¹ : Rˣ) : R)
  have hd_mul : ∀ i : Fin N, d i * dInv i = 1 := fun i ↦ by
    by_cases hik : i = k3
    · subst hik
      simp [d, dInv, Units.mul_inv]
    · simp [d, dInv, Function.update_of_ne hik]
  have hd_inl : ∀ a : Fin 2, d (e (Sum.inl a)) = 1 ∧ dInv (e (Sum.inl a)) = 1 := fun a ↦ by
    have hne : e (Sum.inl a) ≠ k3 := by
      intro heq
      have hval : (e (Sum.inl a)).val = 3 := congrArg Fin.val heq
      have ha_lt : a.val < 2 := a.isLt
      have he_val : (e (Sum.inl a)).val = a.val := by
        simp [e]
      omega
    exact ⟨Function.update_of_ne hne (u : R) (1 : Fin N → R),
      Function.update_of_ne hne ((u⁻¹ : Rˣ) : R) (1 : Fin N → R)⟩
  change Matrix.diagonal d * (Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 1)) *
    Matrix.diagonal dInv = Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 1)
  ext i j
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change d (e x) * (Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 1)) (e x) (e y) * dInv (e y) =
    (Matrix.reindex e e (Matrix.fromBlocks A.1 0 0 1)) (e x) (e y)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      rw [(hd_inl a).1, (hd_inl b).2, one_mul, mul_one]
    | inr b =>
      simp
  | inr a =>
    cases y with
    | inl b =>
      simp
    | inr b =>
      simp only [Matrix.fromBlocks_apply₂₂]
      by_cases hab : a = b
      · subst hab
        simp [hd_mul]
      · simp [Matrix.one_apply_ne hab]

private theorem diagZero_conj_div_mem_elem {N : ℕ} {R : Type} [CommRing R]
    (hBass : HasBassStab R) (hN : 4 ≤ N) (u : Rˣ)
    (s : Matrix.SpecialLinearGroup (Fin N) R) :
    slConjByGL (diagUnitAt ⟨0, by omega⟩ u) s * s⁻¹ ∈ elemSubgroup N R := by
  obtain ⟨_, hPair, hComm⟩ :=
    WhiteheadMennicke.normal_pair_comm_of_hasBassStab R hBass hN
  let k0 : Fin N := ⟨0, by omega⟩
  let k3 : Fin N := ⟨3, by omega⟩
  let g0 := diagUnitAt k0 u
  let g3 := diagUnitAt k3 u
  let w : Matrix.SpecialLinearGroup (Fin N) R :=
    ⟨(g0 * g3⁻¹).1, by
      have hd : GeneralLinearGroup.det (g0 * g3⁻¹) = 1 := by
        rw [map_mul, map_inv, det_diagUnitAt, det_diagUnitAt, mul_inv_cancel]
      exact congrArg Units.val hd⟩
  have hw_conj : slConjByGL g0 s = w * slConjByGL g3 s * w⁻¹ := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [map_mul, map_mul, map_inv]
    have h1 : (slConjByGL g0 s).toGL = g0 * s.toGL * g0⁻¹ := Units.ext rfl
    have h2 : (slConjByGL g3 s).toGL = g3 * s.toGL * g3⁻¹ := Units.ext rfl
    have hw_gl : w.toGL = g0 * g3⁻¹ := Units.ext rfl
    rw [h1, h2, hw_gl]
    group
  obtain ⟨A, hA_mem⟩ := hPair s
  let e : Matrix.SpecialLinearGroup (Fin N) R := s * (slPairEmbed (by omega : 2 ≤ N) R A)⁻¹
  have hs_eq : s = e * slPairEmbed (by omega : 2 ≤ N) R A := by
    dsimp only [e]
    group
  have h3_s : slConjByGL g3 s * s⁻¹ ∈ elemSubgroup N R := by
    rw [hs_eq, map_mul, diagThree_conj_slPairEmbed hN u A]
    have hsimp : (slConjByGL g3 e * slPairEmbed (by omega : 2 ≤ N) R A) *
        (e * slPairEmbed (by omega : 2 ≤ N) R A)⁻¹ = slConjByGL g3 e * e⁻¹ := by
      group
    rw [hsimp]
    exact (elemSubgroup N R).mul_mem (diagUnit_conj_mem_elemSubgroup k3 u hA_mem)
      ((elemSubgroup N R).inv_mem hA_mem)
  have h03 : slConjByGL g0 s * (slConjByGL g3 s)⁻¹ ∈ elemSubgroup N R := by
    rw [hw_conj]
    have hcomm_eq : w * slConjByGL g3 s * w⁻¹ * (slConjByGL g3 s)⁻¹ = ⁅w, slConjByGL g3 s⁆ := by
      rw [commutatorElement_def]
    rw [hcomm_eq]
    exact hComm w (slConjByGL g3 s)
  have hprod : slConjByGL g0 s * s⁻¹ =
      (slConjByGL g0 s * (slConjByGL g3 s)⁻¹) * (slConjByGL g3 s * s⁻¹) := by
    group
  rw [hprod]
  exact (elemSubgroup N R).mul_mem h03 h3_s

private theorem addGroup_fg_of_surjective {A B : Type*} [AddGroup A] [AddGroup B]
    (hFG : AddGroup.FG A) {f : A →+ B} (hf : Function.Surjective f) :
    AddGroup.FG B := by
  obtain ⟨S, hS_cl, hS_fin⟩ := AddGroup.fg_iff.mp hFG
  refine AddGroup.fg_iff.mpr ⟨f '' S, eq_top_iff.mpr fun b _ ↦ ?_, hS_fin.image f⟩
  obtain ⟨a, rfl⟩ := hf b
  have ha : a ∈ AddSubgroup.closure S := hS_cl.symm ▸ trivial
  refine AddSubgroup.closure_induction
    (fun s hs ↦ AddSubgroup.subset_closure ⟨s, hs, rfl⟩)
    (by
      rw [map_zero]
      exact zero_mem _)
    (fun x y _ _ hx hy ↦ by
      rw [map_add]
      exact add_mem hx hy)
    (fun x _ hx ↦ by
      rw [map_neg]
      exact neg_mem hx) ha

/-- **Finiteness and Finite Index of `elemSubgroup N (𝓞 F₀)` inside `SL_N(𝓞 F₀)` (`4 ≤ N`)**:
combines `ArithmeticHomology.arithHomology_fg_and_torsion_le` (`q = 1`),
`DedekindRowReduction`, `WhiteheadMennicke`, and `PadicCokerDescent` to establish normality and
finite index of
`elemSubgroup N (𝓞 F₀)` inside `SL_N(𝓞 F₀)` (`\label{thm:bms-slt-elem-index}`). -/
theorem finiteIndex_elemSubgroup_numberField
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 4 ≤ N) :
    (elemSubgroup N (𝓞 F₀)).Normal ∧
      Finite (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)) ∧
      (elemSubgroup N (𝓞 F₀)).FiniteIndex := by
  have hBass := hasBassStab_ringOfIntegers F₀
  obtain ⟨hNorm, _, hComm⟩ :=
    WhiteheadMennicke.normal_pair_comm_of_hasBassStab (𝓞 F₀) hBass hN
  have _ : (elemSubgroup N (𝓞 F₀)).Normal := hNorm
  let Q := Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) ⧸ elemSubgroup N (𝓞 F₀)
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    intro x y
    refine QuotientGroup.induction_on x fun a ↦ QuotientGroup.induction_on y fun b ↦ ?_
    change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
    rw [QuotientGroup.eq]
    have hcomm_ab : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [hcomm_ab]
    exact hComm b⁻¹ a⁻¹
  have _ : IsMulCommutative Q := ⟨⟨hQ_comm⟩⟩
  let instCG : CommGroup Q :=
    { (inferInstance : Group Q) with mul_comm := hQ_comm }
  let k0 : Fin N := ⟨0, by omega⟩
  have hdiag1 : diagUnitAt k0 (1 : (𝓞 F₀)ˣ) = 1 := by
    apply Units.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k0
      · subst hik
        simp [diagUnitAt]
      · simp [diagUnitAt]
    · simp [diagUnitAt, Matrix.one_apply_ne hij]
  let slRetract : GL (Fin N) (𝓞 F₀) → Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) := fun g ↦
    ⟨(g * (diagUnitAt k0 (GeneralLinearGroup.det g))⁻¹).1, by
      have hd : GeneralLinearGroup.det (g * (diagUnitAt k0 (GeneralLinearGroup.det g))⁻¹) = 1 := by
        rw [map_mul, map_inv, det_diagUnitAt, mul_inv_cancel]
      exact congrArg Units.val hd⟩
  let glToQuot : GL (Fin N) (𝓞 F₀) →* Q :=
    { toFun := fun g ↦ QuotientGroup.mk' (elemSubgroup N (𝓞 F₀)) (slRetract g)
      map_one' := by
        have h1 : slRetract 1 = 1 := by
          apply Subtype.ext
          change (1 * (diagUnitAt k0 (GeneralLinearGroup.det 1))⁻¹).1 = 1
          rw [map_one, one_mul, hdiag1, inv_one]
          rfl
        rw [h1, map_one]
      map_mul' := fun g h ↦ by
        let sg := slRetract g
        let sh := slRetract h
        let dg := diagUnitAt k0 (GeneralLinearGroup.det g)
        let dh := diagUnitAt k0 (GeneralLinearGroup.det h)
        have hprod_eq : slRetract (g * h) = sg * slConjByGL dg sh := by
          apply Matrix.SpecialLinearGroup.toGL_injective
          rw [map_mul]
          have hdet_mul : diagUnitAt k0 (GeneralLinearGroup.det (g * h)) = dg * dh := by
            apply Units.ext
            change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_apply_eq]
              by_cases hik : i = k0
              · subst hik
                simp [map_mul]
              · simp [Function.update_of_ne hik]
            · simp [Matrix.diagonal_apply_ne _ hij]
          have hlhs : (slRetract (g * h)).toGL = g * h * (dg * dh)⁻¹ := by
            apply Units.ext
            change (g * h * (diagUnitAt k0 (GeneralLinearGroup.det (g * h)))⁻¹).1 =
              (g * h * (dg * dh)⁻¹).1
            rw [hdet_mul]
          have hsg_gl : sg.toGL = g * dg⁻¹ := Units.ext rfl
          have hconj_gl : (slConjByGL dg sh).toGL = dg * (h * dh⁻¹) * dg⁻¹ := Units.ext rfl
          rw [hlhs, hsg_gl, hconj_gl]
          group
        rw [hprod_eq, map_mul]
        refine congrArg (QuotientGroup.mk' (elemSubgroup N (𝓞 F₀)) sg * ·) ?_
        apply QuotientGroup.eq.mpr
        have hmem := diagZero_conj_div_mem_elem hBass hN (GeneralLinearGroup.det g) sh
        have hinv := (elemSubgroup N (𝓞 F₀)).inv_mem hmem
        have hconj := hNorm.conj_mem _ hinv (slConjByGL dg sh)⁻¹
        have heq_el : (slConjByGL dg sh)⁻¹ * (slConjByGL dg sh * sh⁻¹)⁻¹ *
            ((slConjByGL dg sh)⁻¹)⁻¹ = (slConjByGL dg sh)⁻¹ * sh := by
          group
        rwa [heq_el] at hconj }
  have hSurjGL : Function.Surjective glToQuot := fun q ↦ by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (elemSubgroup N (𝓞 F₀)) q
    refine ⟨s.toGL, ?_⟩
    have hsl : slRetract s.toGL = s := by
      apply Subtype.ext
      have hd1 : GeneralLinearGroup.det s.toGL = 1 := Matrix.SpecialLinearGroup.coeToGL_det s
      change (s.toGL * (diagUnitAt k0 (GeneralLinearGroup.det s.toGL))⁻¹).1 = s.1
      rw [hd1, hdiag1, inv_one, mul_one]
      rfl
    change QuotientGroup.mk' (elemSubgroup N (𝓞 F₀)) (slRetract s.toGL) =
      QuotientGroup.mk' (elemSubgroup N (𝓞 F₀)) s
    rw [hsl]
  have hFG_H1 : AddGroup.FG (ArithHomology F₀ N 1) :=
    (PaperLib.Algebra.KTheory.VoronoiTorsion.ArithmeticHomology.arithHomology_fg_and_torsion_le
      F₀ (by omega : 1 ≤ N) (by omega : 1 ≤ N)).1
  let A_triv := trivialGLRep ℤ N (𝓞 F₀) ℤ
  let eH1 : ArithHomology F₀ N 1 ≃+ Additive (Group.Abelianization (GL (Fin N) (𝓞 F₀))) :=
    (groupHomology.H1AddEquivOfIsTrivial A_triv).trans
      (TensorProduct.rid ℤ (Additive (Group.Abelianization (GL (Fin N) (𝓞 F₀))))).toAddEquiv
  have hFG_Ab : AddGroup.FG (Additive (Group.Abelianization (GL (Fin N) (𝓞 F₀)))) :=
    addGroup_fg_of_surjective hFG_H1 (f := eH1.toAddMonoidHom) eH1.surjective
  let abLift : Group.Abelianization (GL (Fin N) (𝓞 F₀)) →* Q :=
    Group.Abelianization.lift glToQuot
  have hSurjAb : Function.Surjective abLift.toAdditive := by
    intro y
    obtain ⟨g, hg⟩ := hSurjGL (Additive.toMul y)
    refine ⟨Additive.ofMul (Group.Abelianization.of g), ?_⟩
    change Additive.ofMul (Group.Abelianization.lift glToQuot (Group.Abelianization.of g)) = y
    rw [Group.Abelianization.lift_apply_of, hg, ofMul_toMul]
  let _ : AddCommGroup (Additive Q) := @Additive.addCommGroup Q instCG
  have hFG_Q : AddGroup.FG (Additive Q) :=
    addGroup_fg_of_surjective hFG_Ab hSurjAb
  have hTor_Q : ∀ x : Additive Q, x ∈ addTorsionSubgroup (Additive Q) := by
    intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (elemSubgroup N (𝓞 F₀)) (Additive.toMul x)
    obtain ⟨m, hm_pos, hgm⟩ :=
      WhiteheadMennicke.exists_pow_mem_elem_numberField F₀ hBass hN g
    rw [mem_addTorsionSubgroup_iff]
    refine ⟨m, hm_pos, ?_⟩
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero, ← hg, ← map_pow]
    exact (QuotientGroup.eq_one_iff (g ^ m)).mpr hgm
  have hFinAddQ : Finite (Additive Q) :=
    @PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy.finite_of_fg_torsion.{0}
      (Additive Q) (@Additive.addCommGroup Q instCG) hFG_Q hTor_Q
  have hFinQ : Finite Q := Additive.toMul.finite_iff.mp hFinAddQ
  have hFinIdx : (elemSubgroup N (𝓞 F₀)).FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient _ _ (elemSubgroup N (𝓞 F₀)) hFinQ
  exact ⟨hNorm, hFinQ, hFinIdx⟩

/-! ### 3. Two-Step Finite-Index Torsion Transfer to `H_2(SL_N(𝓞 F₀), ℤ)` and Surjective Cap -/

/-- **Degree-Two `SL_N(𝓞 F₀)` Homology Torsion Transfer (`4 ≤ N`)**:
transfers elementwise torsionness from
`BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀)))` across the finite-index
inclusions `Γ_N(3) ∩ E_N(𝓞 F₀) ≤ E_N(𝓞 F₀) ≤ SL_N(𝓞 F₀)` onto both
`BarHomGroup (SL_N(𝓞 F₀))` and `groupHomology (Rep.trivial ℤ (SL_N(𝓞 F₀)) ℤ) 2`
(`\label{thm:bms-slt-h2-torsion}`). -/
theorem specialLinear_groupH2_torsion_of_congElem
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 4 ≤ N)
    (hTorCong :
      ∀ c : BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))),
        c ∈ addTorsionSubgroup
          (BarHomGroup ↥((pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))))) :
    (∀ c : BarHomGroup (elemSubgroup N (𝓞 F₀)),
        c ∈ addTorsionSubgroup (BarHomGroup (elemSubgroup N (𝓞 F₀)))) ∧
      (∀ c : BarHomGroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)),
        c ∈ addTorsionSubgroup (BarHomGroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)))) ∧
      (∀ z : groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2,
        z ∈ addTorsionSubgroup
          (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) 2)) := by
  let H_cong := (pureCongThree F₀ N).subgroupOf (elemSubgroup N (𝓞 F₀))
  have hIdxCong : H_cong.FiniteIndex :=
    (PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion.finiteIndex_pureCongThree
      F₀ N).2
  have hTorElem : ∀ c : BarHomGroup (elemSubgroup N (𝓞 F₀)),
      c ∈ addTorsionSubgroup (BarHomGroup (elemSubgroup N (𝓞 F₀))) :=
    PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion.addTorsionSubgroup_of_finiteIndex
      (elemSubgroup N (𝓞 F₀)) H_cong hIdxCong hTorCong
  have hIdxElem : (elemSubgroup N (𝓞 F₀)).FiniteIndex :=
    (finiteIndex_elemSubgroup_numberField F₀ hN).2.2
  have hTorSL : ∀ c : BarHomGroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)),
      c ∈ addTorsionSubgroup (BarHomGroup (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))) :=
    PaperLib.Algebra.KTheory.GarlandSiegel.BarTransferTorsion.addTorsionSubgroup_of_finiteIndex
      (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (elemSubgroup N (𝓞 F₀)) hIdxElem hTorElem
  refine ⟨hTorElem, hTorSL, fun z ↦ ?_⟩
  let e := barHomEquivGroupH2 (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀))
  obtain ⟨c, rfl⟩ := e.surjective z
  exact (mem_torsion_groupH2_iff_barHom _ c).mpr (hTorSL c)

/-- **Pure-Torsion Surjection Cardinality and Logarithm Transfer**:
if an abelian group `M` has finite torsion subgroup `addTorsionSubgroup M` and every element of `M`
is torsion, then `M` and every surjective homomorphic image `K` of `M` are finite with
`Nat.card K ≤ Nat.card (addTorsionSubgroup M)` and
`Real.log (Nat.card K : ℝ) ≤ Real.log (Nat.card (addTorsionSubgroup M) : ℝ)`
(`\label{thm:bms-slt-h2-torsion}`). -/
theorem finite_and_log_le_of_surjective_torsion_source {M K : Type*} [AddCommGroup M]
    [AddCommGroup K] (hFinTors : Finite (addTorsionSubgroup M))
    (hAllTors : ∀ z : M, z ∈ addTorsionSubgroup M) {f : M →+ K} (hf : Function.Surjective f) :
    Finite M ∧
      Finite K ∧
      Nat.card K ≤ Nat.card (addTorsionSubgroup M) ∧
      Real.log (Nat.card K : ℝ) ≤ Real.log (Nat.card (addTorsionSubgroup M) : ℝ) := by
  let eTor : addTorsionSubgroup M ≃ M :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hAllTors z⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hFinM : Finite M := @Finite.of_equiv _ _ hFinTors eTor
  have hFinK : Finite K := @Finite.of_surjective _ _ hFinM f hf
  let _ : Finite M := hFinM
  let _ : Finite K := hFinK
  let _ : Finite (addTorsionSubgroup M) := hFinTors
  have hCardEq : Nat.card M = Nat.card (addTorsionSubgroup M) :=
    Nat.card_congr eTor.symm
  have hCardLe : Nat.card K ≤ Nat.card (addTorsionSubgroup M) :=
    (Nat.card_le_card_of_surjective f hf).trans_eq hCardEq
  have hPosK : (0 : ℝ) < (Nat.card K : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := K))
  have hCastLe : (Nat.card K : ℝ) ≤ (Nat.card (addTorsionSubgroup M) : ℝ) := by
    exact_mod_cast hCardLe
  exact ⟨hFinM, hFinK, hCardLe, Real.log_le_log hPosK hCastLe⟩

/-! ### 4. Concrete Ground Witnesses over `PUnit` and `ℚ` -/

/-- Closed `0`-binder ground witness exercising `barHomEquivGroupH2 PUnit`,
`hasBassStab_ringOfIntegers ℚ`, and `finite_and_log_le_of_surjective_torsion_source`
(`\label{prop:bms-slt-ground}`). -/
theorem ground_specialLinear_torsion :
    barHomEquivGroupH2 PUnit.{1} 0 = 0 ∧
      HasBassStab (𝓞 ℚ) ∧
      Nat.card PUnit.{1} ≤ Nat.card (addTorsionSubgroup PUnit.{1}) := by
  have hZero : barHomEquivGroupH2 PUnit.{1} 0 = 0 := map_zero _
  have hBassQ : HasBassStab (𝓞 ℚ) := hasBassStab_ringOfIntegers ℚ
  have hCap := finite_and_log_le_of_surjective_torsion_source
    (M := PUnit.{1}) (K := PUnit.{1}) inferInstance
    (fun _ ↦ ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)
    (f := AddMonoidHom.id PUnit.{1}) Function.surjective_id
  exact ⟨hZero, hBassQ, hCap.2.2.1⟩

end PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialLinearTorsion

end
