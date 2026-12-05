module

public import PaperLib.GroupTheory.CompactLie.BinaryPolyhedralSU2
public import PaperLib.GroupTheory.CompactLie.ClassicalFamilies
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.GroupTheory.Sylow
import TauCeti.Algebra.Group.NormalizerQuotient.Surjective
import TauCeti.Analysis.Complex.RootsOfUnity.Circle
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Polyhedral Normalizers in $\mathrm{SU}(2)$ and Polyhedral Subgroups of $\mathrm{SO}(3)$

Computes the remaining polyhedral normalizers and Weyl quotients in $\mathrm{SU}(2)$ and descends
the classification along `TauCeti.SU2.toSO3 : SU(2) →* SO(3)` under standard Lean axioms:
- Normalizers and Weyl quotients of $Q_8$, $\widetilde{A}_4$, $\widetilde{\Sigma}_4$, and
  $\widetilde{A}_5$ in $\mathrm{SU}(2)$.
- General `TauCeti.SU2.toSO3` correspondence theorems for subgroups containing $-I_2$.
- Closed subgroups of $\mathrm{SO}(3)$: $T_{\mathrm{SO}(3)}$, $\mathrm{O}(2)$, $C_n$, $D_n$,
  $A_4$, $\Sigma_4$, and perfect $A_5$.

## Main declarations

- `Matrix.ker_toSO3_le_iff_neg_one_mem`, `Matrix.comap_map_toSO3_eq_self`,
  `Matrix.natCard_map_toSO3`, `Matrix.normalizer_map_toSO3`,
  `Matrix.normalizerQuotientMapToSO3Equiv`.
- `Matrix.normalizer_binaryDihedralSubgroup_two`, `Matrix.binaryDihedralTwoNormalizerQuotientEquiv`,
  `Matrix.normalizer_binaryTetrahedralSU2`, `Matrix.binaryTetrahedralNormalizerQuotientEquiv`,
  `Matrix.normalizer_binaryOctahedralSU2`, `Matrix.normalizer_binaryIcosahedralSU2`.
- `Matrix.so3TorusHom`, `Matrix.so3TorusEquiv`, `Matrix.so3TorusNormalizer`,
  `Matrix.so3CyclicSubgroup`, `Matrix.so3DihedralSubgroup`, `Matrix.tetrahedralSO3`,
  `Matrix.octahedralSO3`, `Matrix.icosahedralSO3`,
  `Matrix.subsingleton_abelianization_icosahedralSO3`.

## Source correspondence

- `sec:polyso3`, `prop:polyso3-descent`, `thm:polyso3-su2-normalizers`,
  `def:polyso3-subgroups`, `thm:polyso3-so3-classification`.
-/

public section

open TauCeti TauCeti.SU2
open scoped Real Quaternion

namespace Matrix

section Helpers

private lemma isClosed_of_finite_so3 {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    [Finite H] : IsClosed (H : Set (specialOrthogonalGroup (Fin 3) ℝ)) :=
  let _ : Finite (H : Set (specialOrthogonalGroup (Fin 3) ℝ)) := Finite.of_equiv H (Equiv.refl _)
  (Set.toFinite (H : Set (specialOrthogonalGroup (Fin 3) ℝ))).isClosed

private lemma finite_map_toSO3 {H : Subgroup SU2} [Finite H] : Finite (H.map toSO3) :=
  Finite.of_surjective (fun x : H ↦ (⟨toSO3 x.1, x.1, x.2, rfl⟩ : H.map toSO3))
    fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private lemma subsingleton_normalizerQuotient_of_eq {G : Type*} [Group G] {H : Subgroup G}
    (hN : Subgroup.normalizer (H : Set G) = H) : Subsingleton H.normalizerQuotient := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on with | H x =>
  induction b using QuotientGroup.induction_on with | H y =>
  exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (H.mul_mem
    (H.inv_mem ((SetLike.ext_iff.mp hN _).mp x.2)) ((SetLike.ext_iff.mp hN _).mp y.2)))

private noncomputable def mulEquivZModTwoOfCardTwo {W : Type*} [Group W] (hW : Nat.card W = 2) :
    W ≃* Multiplicative (ZMod 2) := by
  have : Finite W := Nat.finite_of_card_ne_zero (by omega); classical
  let _ : Fintype W := Fintype.ofFinite W
  have hfc : Fintype.card W = 2 := by rwa [← Nat.card_eq_fintype_card]
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let g := Classical.choose (exists_ne (1 : W))
  have hg1 : g ≠ 1 := Classical.choose_spec (exists_ne (1 : W))
  have hg2 : g * g = 1 := by simpa [sq, hfc] using pow_card_eq_one (x := g)
  have hall : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have hm1 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hm2 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) *
      Multiplicative.ofAdd 1 = 1 := by decide
  let f : Multiplicative (ZMod 2) →* W :=
    { toFun := fun k ↦ if k = 1 then 1 else g, map_one' := by simp
      map_mul' := fun a b ↦ by
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp [hm1, hm2, hg2] }
  refine (MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab ↦ ?_, by rw [Fintype.card_multiplicative, ZMod.card, hfc]⟩)).symm
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
  exacts [rfl, absurd (by simpa [f, hm1] using hab.symm) hg1,
    absurd (by simpa [f, hm1] using hab) hg1, rfl]

private lemma natCard_normalizerQuotient_of_eq_two_mul {G : Type*} [Group G]
    {H N : Subgroup G} [Finite N] (hH : H ≤ N) (hN : Subgroup.normalizer (H : Set G) = N)
    (hcard : Nat.card N = 2 * Nat.card H) : Nat.card H.normalizerQuotient = 2 := by
  have : Finite H := Finite.of_injective (Subgroup.inclusion hH) (Subgroup.inclusion_injective hH)
  have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (H.subgroupOf (Subgroup.normalizer (H : Set G)))
  let e : H.subgroupOf (Subgroup.normalizer (H : Set G)) ≃ H :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have : 0 < Nat.card H := Nat.card_pos (α := H)
  rw [show Nat.card (Subgroup.normalizer (H : Set G)) = Nat.card N by rw [hN],
    Nat.card_congr e, hcard] at hprod
  change 2 * Nat.card H = Nat.card H.normalizerQuotient * Nat.card H at hprod; nlinarith

private lemma torusHom_neg_one_mem_ker_toSO3 : torusHom (-1) ∈ toSO3.ker := by
  rw [MonoidHom.mem_ker, toSO3_eq_one_iff, coe_torusHom]
  right; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma eq_one_or_eq_torusHom_neg_one_of_mem_ker_toSO3 {g : SU2} (hg : g ∈ toSO3.ker) :
    g = 1 ∨ g = torusHom (-1) := by
  rcases (toSO3_eq_one_iff g).mp (MonoidHom.mem_ker.mp hg) with h1 | hm1
  · exact Or.inl (Subtype.ext (by simpa using h1))
  · exact Or.inr (Subtype.ext (by
      rw [hm1, coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp))

private lemma torusHom_neg_one_ne_one : torusHom (-1) ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun g : SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [coe_torusHom, torusMatrix_apply_zero_zero, Circle.coe_neg, Circle.coe_one,
    OneMemClass.coe_one, one_apply_eq] at h0; norm_num at h0

private lemma unitary_quat_sq (q : unitary ℍ[ℝ]) :
    (q : ℍ[ℝ]) ^ 2 = (2 * (q : ℍ[ℝ]).re) • (q : ℍ[ℝ]) - 1 := by
  have hns : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 +
      (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    simpa [Quaternion.normSq_def', sq] using
      (Quaternion.mem_unitary_iff_normSq_eq_one (q : ℍ[ℝ])).mp q.2
  ext <;> simp [sq] <;> linarith

end Helpers

section DescentGeneral

/-- The kernel of `TauCeti.SU2.toSO3` lies in $H \le \mathrm{SU}(2)$ iff $-I_2 \in H$. -/
theorem ker_toSO3_le_iff_neg_one_mem {H : Subgroup SU2} : toSO3.ker ≤ H ↔ torusHom (-1) ∈ H :=
  ⟨fun h ↦ h torusHom_neg_one_mem_ker_toSO3, fun h _ hg ↦
    (eq_one_or_eq_torusHom_neg_one_of_mem_ker_toSO3 hg).elim (fun h1 ↦ h1 ▸ H.one_mem) (· ▸ h)⟩

/-- Taking the preimage of `H.map toSO3` under `toSO3` recovers $H$ when $-I_2 \in H$. -/
theorem comap_map_toSO3_eq_self {H : Subgroup SU2} (hneg : torusHom (-1) ∈ H) :
    (H.map toSO3).comap toSO3 = H := by
  ext g; simp only [Subgroup.mem_comap, Subgroup.mem_map]
  refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩; rintro ⟨x, hx, hxg⟩
  have hker : g * x⁻¹ ∈ toSO3.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxg, mul_inv_cancel]
  simpa [mul_assoc] using H.mul_mem (ker_toSO3_le_iff_neg_one_mem.mpr hneg hker) hx

/-- For $H \le \mathrm{SU}(2)$ with $-I_2 \in H$, $2 |H.\mathrm{map\ toSO3}| = |H|$. -/
theorem natCard_map_toSO3 {H : Subgroup SU2} (hneg : torusHom (-1) ∈ H) :
    2 * Nat.card (H.map toSO3) = Nat.card H := by
  let ψ : H →* H.map toSO3 :=
    (toSO3.comp H.subtype).codRestrict (H.map toSO3) fun x ↦ ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective ψ := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have hker : ψ.ker = toSO3.ker.subgroupOf H := by
    ext ⟨x, hx⟩; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
      OneMemClass.coe_one]; rfl
  have eKer : ψ.ker ≃ toSO3.ker :=
    hker ▸ (Subgroup.subgroupOfEquivOfLe (ker_toSO3_le_iff_neg_one_mem.mpr hneg)).toEquiv
  have hcardKer : Nat.card toSO3.ker = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨1, ⟨torusHom (-1), torusHom_neg_one_mem_ker_toSO3⟩,
      fun h ↦ torusHom_neg_one_ne_one (congrArg Subtype.val h.symm),
      Set.eq_univ_of_forall fun x ↦ ?_⟩
    rcases eq_one_or_eq_torusHom_neg_one_of_mem_ker_toSO3 x.2 with hx | hx <;>
      simp [Subtype.ext_iff, hx]
  have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv,
    Nat.card_congr eKer, hcardKer] at hprod; linarith

/-- Normalizers commute with `Subgroup.map toSO3` when $-I_2 \in H$. -/
theorem normalizer_map_toSO3 {H : Subgroup SU2} (hneg : torusHom (-1) ∈ H) :
    Subgroup.normalizer ((H.map toSO3 : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) :
        Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      (Subgroup.normalizer (H : Set SU2)).map toSO3 := by
  have hcomap := Subgroup.comap_normalizer_eq_of_surjective (H.map toSO3) toSO3_surjective
  rw [comap_map_toSO3_eq_self hneg] at hcomap
  rw [← hcomap, Subgroup.map_comap_eq_self_of_surjective toSO3_surjective]

/-- Canonical Weyl-quotient isomorphism for `H.map toSO3` when $-I_2 \in H$. -/
noncomputable def normalizerQuotientMapToSO3Equiv {H : Subgroup SU2}
    (hneg : torusHom (-1) ∈ H) : (H.map toSO3).normalizerQuotient ≃* H.normalizerQuotient :=
  (Subgroup.normalizerQuotientEquivOfComapEq H (H.map toSO3) toSO3 toSO3_surjective
    (comap_map_toSO3_eq_self hneg)).symm

end DescentGeneral

section SU2PolyhedralNormalizers

private def so3V4Axis (a : Fin 3) : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨diagonal fun i ↦ if i = a then 1 else -1, mem_specialOrthogonalGroup_iff.mpr
    ⟨by rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
        ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp,
     by fin_cases a <;> simp [det_diagonal, Fin.prod_univ_three]⟩⟩

private lemma so3V4Axis_injective : Function.Injective so3V4Axis := fun a b hab ↦ by
  by_contra hne
  have h := congrFun (congrFun (congrArg Subtype.val hab) a) a; norm_num [so3V4Axis, hne] at h

private lemma so3V4Axis_ne_one (a : Fin 3) : so3V4Axis a ≠ 1 := fun h ↦ by
  have h' := congrFun (congrFun (congrArg Subtype.val h) (a + 1)) (a + 1)
  fin_cases a <;> norm_num [so3V4Axis] at h'

private lemma so3V4Axis_sq (a : Fin 3) : so3V4Axis a * so3V4Axis a = 1 := Subtype.ext <| by
  ext i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [so3V4Axis]

private lemma so3V4Axis_comm (a b : Fin 3) :
    so3V4Axis a * so3V4Axis b = so3V4Axis b * so3V4Axis a := Subtype.ext <| by
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _

private lemma so3V4Axis_one_mul_two : so3V4Axis 1 * so3V4Axis 2 = so3V4Axis 0 := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3V4Axis]

private lemma toSO3_weylElement_inv : toSO3 weylElement⁻¹ = so3V4Axis 1 := by
  refine Subtype.ext ?_; rw [coe_toSO3, pauliRotation_eq_iff]; intro x
  rw [Submonoid.coe_inclusion, coe_weylElement_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so3V4Axis, mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_two, pauli_apply, star_eq_conjTranspose] <;> ring

private lemma toSO3_weylElement : toSO3 weylElement = so3V4Axis 1 := by
  rw [← inv_inv weylElement, map_inv, toSO3_weylElement_inv,
    inv_eq_of_mul_eq_one_right (so3V4Axis_sq 1)]

private lemma toSO3_binaryDihedralRotation_two :
    toSO3 (binaryDihedralRotation 2) = so3V4Axis 2 := by
  apply Subtype.ext; rw [binaryDihedralRotation_def, coe_toSO3_torusHom]
  have h1 : (ZMod.toCircle (1 : ZMod (2 * 2)) : ℂ) ^ 2 = -1 := by
    have hval := ZMod.toCircle_natCast (N := 2 * 2) 1
    rw [Nat.cast_one] at hval; rw [sq, hval, ← Complex.exp_add]
    convert Complex.exp_pi_mul_I using 2; push_cast; ring
  rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3V4Axis]

private lemma so3V4Axis_mem_map_q8 (a : Fin 3) :
    so3V4Axis a ∈ (binaryDihedralSubgroup 2).map toSO3 := by
  fin_cases a
  · exact ⟨_, mul_mem (binaryDihedralRotation_mem_binaryDihedralSubgroup 2)
      (inv_mem (weylElement_mem_binaryDihedralSubgroup 2)), by
      rw [map_mul, toSO3_binaryDihedralRotation_two, toSO3_weylElement_inv, so3V4Axis_comm,
        so3V4Axis_one_mul_two]; rfl⟩
  · exact ⟨_, inv_mem (weylElement_mem_binaryDihedralSubgroup 2), toSO3_weylElement_inv⟩
  · exact ⟨_, binaryDihedralRotation_mem_binaryDihedralSubgroup 2, toSO3_binaryDihedralRotation_two⟩

private lemma mem_map_q8_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ (binaryDihedralSubgroup 2).map toSO3 ↔ R = 1 ∨ ∃ a : Fin 3, R = so3V4Axis a := by
  have hsq2 : so3V4Axis 2 ^ 2 = 1 := (sq _).trans (so3V4Axis_sq 2)
  have hpow (j : ℕ) : so3V4Axis 2 ^ j = 1 ∨ so3V4Axis 2 ^ j = so3V4Axis 2 := by
    rw [← Nat.div_add_mod j 2, pow_add, pow_mul, hsq2, one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ Subgroup.one_mem _) fun ⟨a, ha⟩ ↦
    ha ▸ so3V4Axis_mem_map_q8 a⟩
  rintro ⟨g, hg, rfl⟩
  obtain ⟨j, -, rfl | rfl⟩ := (mem_binaryDihedralSubgroup_iff 2).mp hg
  · rw [map_pow, toSO3_binaryDihedralRotation_two]; exact (hpow j).imp id fun h ↦ ⟨2, h⟩
  · rw [map_mul, map_pow, toSO3_weylElement_inv, toSO3_binaryDihedralRotation_two]
    rcases hpow j with h | h
    · exact Or.inr ⟨1, by rw [h, mul_one]⟩
    · exact Or.inr ⟨0, by rw [h, so3V4Axis_one_mul_two]⟩

private lemma exists_so3V4Axis_conj (g : Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2))
    (a : Fin 3) : ∃ b : Fin 3, toSO3 g.1 * so3V4Axis a * (toSO3 g.1)⁻¹ = so3V4Axis b := by
  obtain ⟨x, hx, hxa⟩ := so3V4Axis_mem_map_q8 a
  have hmem : toSO3 g.1 * so3V4Axis a * (toSO3 g.1)⁻¹ ∈ (binaryDihedralSubgroup 2).map toSO3 :=
    ⟨g.1 * x * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 x).mp hx, by simp [hxa]⟩
  rcases mem_map_q8_iff.mp hmem with h1 | ⟨b, hb⟩
  · exact absurd (by simpa [mul_assoc] using congrArg ((toSO3 g.1)⁻¹ * · * toSO3 g.1) h1)
      (so3V4Axis_ne_one a)
  · exact ⟨b, hb⟩

private noncomputable def q8NormPerm :
    Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2) →* Equiv.Perm (Fin 3) where
  toFun g := Equiv.ofBijective (fun a ↦ Classical.choose (exists_so3V4Axis_conj g a))
    (Finite.injective_iff_bijective.mp fun a b hab ↦ so3V4Axis_injective <| by
      have ha := Classical.choose_spec (exists_so3V4Axis_conj g a)
      have hb := Classical.choose_spec (exists_so3V4Axis_conj g b)
      calc so3V4Axis a
          = (toSO3 g.1)⁻¹ * (toSO3 g.1 * so3V4Axis a * (toSO3 g.1)⁻¹) * toSO3 g.1 := by group
        _ = (toSO3 g.1)⁻¹ * (toSO3 g.1 * so3V4Axis b * (toSO3 g.1)⁻¹) * toSO3 g.1 := by
            rw [ha, hab, ← hb]
        _ = so3V4Axis b := by group)
  map_one' := Equiv.ext fun a ↦ so3V4Axis_injective <| by
    simpa using (Classical.choose_spec (exists_so3V4Axis_conj 1 a)).symm
  map_mul' g₁ g₂ := Equiv.ext fun a ↦ so3V4Axis_injective <| by
    have h12 := (Classical.choose_spec (exists_so3V4Axis_conj (g₁ * g₂) a)).symm
    have h2 := (Classical.choose_spec (exists_so3V4Axis_conj g₂ a)).symm
    have h1 := (Classical.choose_spec (exists_so3V4Axis_conj g₁
      (Classical.choose (exists_so3V4Axis_conj g₂ a)))).symm
    simp only [Equiv.Perm.mul_apply, Equiv.ofBijective_apply]
    rw [h12, h1, h2]; simp [mul_assoc]

private lemma so3V4Axis_q8NormPerm (g : Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2))
    (a : Fin 3) : so3V4Axis (q8NormPerm g a) = toSO3 g.1 * so3V4Axis a * (toSO3 g.1)⁻¹ :=
  (Classical.choose_spec (exists_so3V4Axis_conj g a)).symm

private lemma ker_q8NormPerm :
    q8NormPerm.ker = (binaryDihedralSubgroup 2).subgroupOf
      (Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2)) := by
  ext g; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]; constructor
  · intro hker
    let R := toSO3 g.1
    have hcomm : ∀ a : Fin 3, R * so3V4Axis a = so3V4Axis a * R := fun a ↦ by
      have ha := so3V4Axis_q8NormPerm g a; rw [hker] at ha; simpa [R] using congrArg (· * R) ha.symm
    have hoff : ∀ i j : Fin 3, i ≠ j → R.1 i j = 0 := fun i j hij ↦ by
      have hc := congrFun (congrFun (congrArg Subtype.val (hcomm i)) i) j
      simp only [Submonoid.coe_mul, so3V4Axis, mul_diagonal, diagonal_mul, hij.symm, ↓reduceIte,
        mul_neg, mul_one, one_mul] at hc; linarith
    have hRdiag : R.1 = diagonal fun i ↦ R.1 i i := by
      ext i j; by_cases h : i = j <;> simp [h, hoff]
    have hsq : ∀ i : Fin 3, R.1 i i = 1 ∨ R.1 i i = -1 := fun i ↦ by
      have hmul : R.1 * R.1ᵀ = 1 := by
        simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using R.2.1.2
      rw [hRdiag, diagonal_transpose, diagonal_mul_diagonal] at hmul
      exact mul_self_eq_one_iff.mp (by simpa using congrFun (congrFun hmul i) i)
    have hdet : R.1 0 0 * R.1 1 1 * R.1 2 2 = 1 := by
      have hd := (mem_specialOrthogonalGroup_iff.mp R.2).2
      rwa [hRdiag, det_diagonal, Fin.prod_univ_three] at hd
    have hRmem : R ∈ (binaryDihedralSubgroup 2).map toSO3 := by
      rw [mem_map_q8_iff]
      rcases hsq 0 with h0 | h0 <;> rcases hsq 1 with h1 | h1 <;> rcases hsq 2 with h2 | h2 <;>
        try (exfalso; rw [h0, h1, h2] at hdet; linarith)
      · exact Or.inl (Subtype.ext (by
          rw [hRdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]))
      · exact Or.inr ⟨0, Subtype.ext (by
          rw [hRdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3V4Axis, h0, h1, h2])⟩
      · exact Or.inr ⟨1, Subtype.ext (by
          rw [hRdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3V4Axis, h0, h1, h2])⟩
      · exact Or.inr ⟨2, Subtype.ext (by
          rw [hRdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [so3V4Axis, h0, h1, h2])⟩
    have hg' : g.1 ∈ ((binaryDihedralSubgroup 2).map toSO3).comap toSO3 := hRmem
    rwa [comap_map_toSO3_eq_self (torusHom_neg_one_mem_binaryDihedralSubgroup 2)] at hg'
  · intro hg; refine Equiv.ext fun a ↦ so3V4Axis_injective ?_
    rw [so3V4Axis_q8NormPerm, Equiv.Perm.one_apply]
    rcases mem_map_q8_iff.mp ⟨g.1, hg, rfl⟩ with h1 | ⟨c, hc⟩
    · simp [h1]
    · rw [hc, so3V4Axis_comm, mul_inv_cancel_right]

private noncomputable def so3TorusAux : Circle →* specialOrthogonalGroup (Fin 3) ℝ where
  toFun z :=
    ⟨!![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1], by
      have hns : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
      refine mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
      · rw [mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hns]
      · simp [det_fin_three]; nlinarith [hns]⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z₁ z₂ := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma coe_so3TorusAux (z : Circle) :
    (so3TorusAux z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1] := rfl

private lemma toSO3_torusAux (z : Circle) : toSO3 (torusHom z) = so3TorusAux (z ^ 2) := by
  apply Subtype.ext; rw [coe_toSO3_torusHom, coe_so3TorusAux, ← Circle.coe_pow]

private lemma q8NormPerm_octahedralGen :
    q8NormPerm ⟨octahedralGenSU2,
      binaryOctahedralSU2_le_normalizer_binaryDihedralSubgroup_two
        octahedralGenSU2_mem_binaryOctahedralSU2⟩ = Equiv.swap 0 1 := by
  let z0 : Circle := ⟨⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩, mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_eq_sqrt_sq_add_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)⟩
  have hz0_inv : (z0 : ℂ)⁻¹ = ⟨Real.sqrt 2 / 2, -Real.sqrt 2 / 2⟩ :=
    inv_eq_of_mul_eq_one_right (Complex.ext
      (by simp only [Complex.mul_re, Complex.one_re, z0]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
      (by simp only [Complex.mul_im, Complex.one_im, z0]; ring))
  have hoct_tor : octahedralGenSU2 = torusHom z0 := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [octahedralGenSU2_def, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
      Quaternion.coe_octahedralGen, Quaternion.toComplexMatrix_apply, coe_torusHom]
    fin_cases i <;> fin_cases j
    · change _ = torusMatrix z0 0 0; rw [torusMatrix_apply_zero_zero]
      exact Complex.ext (by simp [z0]) (by simp [z0])
    · change _ = torusMatrix z0 0 1; rw [torusMatrix_apply_zero_one]; simp
    · change _ = torusMatrix z0 1 0; rw [torusMatrix_apply_one_zero]; simp
    · change _ = torusMatrix z0 1 1; rw [torusMatrix_apply_one_one, hz0_inv]
      exact Complex.ext (by simp) (by simp; ring)
  let iC : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hz0_sq : z0 ^ 2 = iC := Circle.ext <| by
    rw [Circle.coe_pow, sq]; refine Complex.ext ?_ ?_ <;>
      simp only [Complex.mul_re, Complex.mul_im, z0, iC, Complex.I_re, Complex.I_im] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hiC_inv : ((iC⁻¹ : Circle) : ℂ) = -Complex.I := by rw [Circle.coe_inv]; simp [iC]
  have hR : toSO3 octahedralGenSU2 = so3TorusAux iC := by rw [hoct_tor, toSO3_torusAux, hz0_sq]
  have hiC : ((iC : Circle) : ℂ) = Complex.I := rfl
  exact Equiv.ext fun a ↦ so3V4Axis_injective <| by
    rw [so3V4Axis_q8NormPerm, hR, ← map_inv]; apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_so3TorusAux, coe_so3TorusAux, hiC, hiC_inv]
    have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> decide
    rcases ha3 with rfl | rfl | rfl
    · rw [Equiv.swap_apply_left]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [so3V4Axis, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three, Matrix.diagonal_apply]
    · rw [Equiv.swap_apply_right]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [so3V4Axis, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three, Matrix.diagonal_apply]
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [so3V4Axis, Matrix.mul_apply, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three, Matrix.diagonal_apply]

private lemma exists_tet_orderThree_notMem_q8 :
    ∃ t ∈ binaryTetrahedralSU2,
      t ∉ binaryDihedralSubgroup 2 ∧ t ^ 3 ∈ binaryDihedralSubgroup 2 := by
  obtain ⟨qt, hqt⟩ := Quaternion.binaryTetrahedralCubicHom_surjective (Multiplicative.ofAdd 1)
  refine ⟨Quaternion.unitaryEquivSpecialUnitaryGroup qt.1,
    mem_binaryTetrahedralSU2_iff.mpr (by simp [qt.2]), fun h ↦ ?_, ?_⟩
  · have hker : qt ∈ Quaternion.binaryTetrahedralCubicHom.ker := by
      rwa [Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf,
        Quaternion.mem_binaryDihedralUnitarySubgroup_iff]
    exact (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective (hqt ▸ hker))
  · have hq3 : qt ^ 3 ∈ Quaternion.binaryTetrahedralCubicHom.ker := by
      rw [MonoidHom.mem_ker, map_pow, hqt]; decide
    have hmem : (qt.1 ^ 3 : unitary ℍ[ℝ]) ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
      Quaternion.map_ker_binaryTetrahedralCubicHom ▸ ⟨qt ^ 3, hq3, rfl⟩
    rwa [Quaternion.mem_binaryDihedralUnitarySubgroup_iff, map_pow] at hmem

private lemma perm3_eq_top_of_dvd {H : Subgroup (Equiv.Perm (Fin 3))}
    (h2 : ∃ x ∈ H, x ^ 2 = 1 ∧ x ≠ 1) (h3 : ∃ y ∈ H, y ^ 3 = 1 ∧ y ≠ 1) : H = ⊤ := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩; let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x, hx, hx2, hx1⟩ := h2; obtain ⟨y, hy, hy3, hy1⟩ := h3
  have hd2 : 2 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨x, hx⟩ : H)
    rwa [Subgroup.orderOf_mk, orderOf_eq_prime hx2 hx1] at h
  have hd3 : 3 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨y, hy⟩ : H)
    rwa [Subgroup.orderOf_mk, orderOf_eq_prime hy3 hy1] at h
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num
  have hle : Nat.card H ≤ 6 :=
    (Nat.card_le_card_of_injective _ H.subtype_injective).trans_eq hcard
  have hpos : 0 < Nat.card H := Nat.card_pos
  exact Subgroup.eq_top_of_card_eq _ (by omega)

private lemma q8NormPerm_surjective : Function.Surjective q8NormPerm := by
  obtain ⟨t, ht_tet, ht_nq, ht3⟩ := exists_tet_orderThree_notMem_q8
  let tn : Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2) :=
    ⟨t, binaryOctahedralSU2_le_normalizer_binaryDihedralSubgroup_two
      (binaryTetrahedralSU2_le_binaryOctahedralSU2 ht_tet)⟩
  let onorm : Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2) :=
    ⟨octahedralGenSU2, binaryOctahedralSU2_le_normalizer_binaryDihedralSubgroup_two
      octahedralGenSU2_mem_binaryOctahedralSU2⟩
  have hσ_ne : q8NormPerm tn ≠ 1 := fun h1 ↦ ht_nq (by
    have hker : tn ∈ q8NormPerm.ker := h1; rwa [ker_q8NormPerm, Subgroup.mem_subgroupOf] at hker)
  have hσ_cube : q8NormPerm tn ^ 3 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, ker_q8NormPerm, Subgroup.mem_subgroupOf]; exact ht3
  exact MonoidHom.range_eq_top.mp <| perm3_eq_top_of_dvd
    ⟨Equiv.swap 0 1, ⟨onorm, q8NormPerm_octahedralGen⟩,
      by rw [sq, Equiv.swap_mul_self], fun h ↦ by simpa using congrArg (· (0 : Fin 3)) h⟩
    ⟨q8NormPerm tn, ⟨tn, rfl⟩, hσ_cube, hσ_ne⟩

private noncomputable def q8NormalizerQuotientEquivPerm :
    (binaryDihedralSubgroup 2).normalizerQuotient ≃* Equiv.Perm (Fin 3) :=
  (QuotientGroup.congr _ _ (MulEquiv.refl _) (by ext x; simp [ker_q8NormPerm])).trans
    (QuotientGroup.quotientKerEquivOfSurjective q8NormPerm q8NormPerm_surjective)

/-- The Weyl group $W_{\mathrm{SU}(2)}(Q_8)$ has cardinality $6$. -/
theorem natCard_binaryDihedralSubgroup_two_normalizerQuotient :
    Nat.card (binaryDihedralSubgroup 2).normalizerQuotient = 6 := by
  rw [Nat.card_congr q8NormalizerQuotientEquivPerm.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num

/-- The normalizer of $Q_8$ in $\mathrm{SU}(2)$ equals $\widetilde{\Sigma}_4$. -/
theorem normalizer_binaryDihedralSubgroup_two :
    Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2) = binaryOctahedralSU2 := by
  have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup
    ((binaryDihedralSubgroup 2).subgroupOf
      (Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2)))
  let eK : (binaryDihedralSubgroup 2).subgroupOf
      (Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2)) ≃ binaryDihedralSubgroup 2 :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, Subgroup.le_normalizer x.2⟩, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr eK, natCard_binaryDihedralSubgroup, show
      Nat.card ((Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2)) ⧸
        (binaryDihedralSubgroup 2).subgroupOf _) = 6 from
      natCard_binaryDihedralSubgroup_two_normalizerQuotient] at hprod
  let _ : Finite (Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2)) :=
    Nat.finite_of_card_ne_zero (by omega)
  exact (Subgroup.eq_of_le_of_card_ge binaryOctahedralSU2_le_normalizer_binaryDihedralSubgroup_two
    (by rw [natCard_binaryOctahedralSU2]; omega)).symm

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SU}(2)}(Q_8) \simeq^* D_3$ (order $6$). -/
noncomputable def binaryDihedralTwoNormalizerQuotientEquiv :
    (binaryDihedralSubgroup 2).normalizerQuotient ≃* DihedralGroup 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs1 : s1 * s1 = 1 := Equiv.swap_mul_self _ _
  have hs2 : s2 * s2 = 1 := Equiv.swap_mul_self _ _
  have hs1_ne : s1 ≠ 1 := fun h ↦ by simpa [s1] using congrArg (· (0 : Fin 3)) h
  have hs2_ne : s2 ≠ 1 := fun h ↦ by simpa [s2] using congrArg (· (1 : Fin 3)) h
  have hcube : (s1 * s2) ^ 3 = 1 := Equiv.ext fun i ↦ by fin_cases i <;> decide
  have hne3 : s1 * s2 ≠ 1 := fun h ↦ by
    have h0 := congrArg (· (0 : Fin 3)) h; revert h0; decide
  have hord : orderOf (s1 * s2) = 3 := orderOf_eq_prime hcube hne3
  have hgen : Subgroup.closure ({s1, s2} : Set (Equiv.Perm (Fin 3))) = ⊤ :=
    perm3_eq_top_of_dvd
      ⟨s1, Subgroup.subset_closure (Or.inl rfl), by rw [sq, hs1], hs1_ne⟩
      ⟨s1 * s2, mul_mem (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.subset_closure (Or.inr rfl)), hcube, hne3⟩
  exact q8NormalizerQuotientEquivPerm.trans
    (TauCeti.dihedralGroupMulEquiv hs1 hs2 hs1_ne hs2_ne hord hgen).symm

private lemma re_of_mem_tet_diff_q8 {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryTetrahedralSubgroup)
    (hnq : q ∉ Quaternion.binaryDihedralUnitarySubgroup 2) :
    (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2 := by
  have hc_ne : Quaternion.binaryTetrahedralCubicHom ⟨q, hq⟩ ≠ 1 := fun h ↦ hnq (by
    have hker : ⟨q, hq⟩ ∈ Quaternion.binaryTetrahedralCubicHom.ker := h
    rwa [Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf] at hker)
  let f : Multiplicative (ZMod 3) → ℝ → ℕ :=
    fun c r ↦ if c ≠ 1 ∧ r ≠ 1 / 2 ∧ r ≠ -1 / 2 then 1 else 0
  have hsum0 : ∑ y : Quaternion.binaryTetrahedralSubgroup,
      f (Quaternion.binaryTetrahedralCubicHom y) ((y.1 : ℍ[ℝ]).re) = 0 := by
    rw [Quaternion.sum_binaryTetrahedralSubgroup_cubic_re]; simp [f]
  have hterm0 : f (Quaternion.binaryTetrahedralCubicHom ⟨q, hq⟩) ((q : ℍ[ℝ]).re) = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨q, hq⟩ : Quaternion.binaryTetrahedralSubgroup))).trans hsum0.le)
  by_contra hnot; push Not at hnot
  have h1 : f (Quaternion.binaryTetrahedralCubicHom ⟨q, hq⟩) ((q : ℍ[ℝ]).re) = 1 :=
    ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hc_ne, hnot.1, hnot.2⟩).elim
  omega

private lemma pow_six_eq_one_of_re_eq_half {q : unitary ℍ[ℝ]}
    (hq : (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2) : q ^ 6 = 1 := by
  have hs2 : (2 * (q : ℍ[ℝ]).re) * (2 * (q : ℍ[ℝ]).re) = 1 := by
    rcases hq with h | h <;> (rw [h]; norm_num)
  have hq3 : (q : ℍ[ℝ]) ^ 3 = -((2 * (q : ℍ[ℝ]).re) • (1 : ℍ[ℝ])) := by
    rw [pow_succ, unitary_quat_sq, sub_mul, one_mul, smul_mul_assoc,
      show (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = (q : ℍ[ℝ]) ^ 2 from (sq _).symm, unitary_quat_sq,
      smul_sub, smul_smul, hs2, one_smul]
    abel
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul]; apply Subtype.ext
  rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hq3, sq, neg_mul_neg, smul_mul_smul, hs2,
    one_smul, one_mul, OneMemClass.coe_one]

private lemma mem_q8_iff_mem_tet_pow_four {g : SU2} :
    g ∈ binaryDihedralSubgroup 2 ↔ g ∈ binaryTetrahedralSU2 ∧ g ^ 4 = 1 := by
  refine ⟨fun hg ↦ ⟨binaryDihedralSubgroup_two_le_binaryTetrahedralSU2 hg, ?_⟩, fun ⟨ht, h4⟩ ↦ ?_⟩
  · by_cases htor : g ∈ torus
    · obtain ⟨j, rfl⟩ := (mem_su2CyclicSubgroup_iff 4).mp
        (binaryDihedralSubgroup_inf_torus 2 ▸ Subgroup.mem_inf.mpr ⟨hg, htor⟩)
      rw [← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul, AddChar.map_zero_eq_one, map_one]
    · exact pow_four_eq_one_of_mem_pin2Subgroup_notMem_torus
        (binaryDihedralSubgroup_le_pin2Subgroup 2 hg) htor
  · by_contra hnq
    set q := Quaternion.unitaryEquivSpecialUnitaryGroup.symm g
    have hqQ : q ∉ Quaternion.binaryDihedralUnitarySubgroup 2 := fun h ↦ hnq (by
      rwa [Quaternion.mem_binaryDihedralUnitarySubgroup_iff, MulEquiv.apply_symm_apply] at h)
    have hre := re_of_mem_tet_diff_q8 (mem_binaryTetrahedralSU2_iff.mp ht) hqQ
    have hq4 : q ^ 4 = 1 := by
      have h' := congrArg Quaternion.unitaryEquivSpecialUnitaryGroup.symm h4
      rwa [map_pow, map_one] at h'
    have hq2 : q ^ 2 = 1 := by
      calc q ^ 2 = q ^ 6 * (q ^ 4)⁻¹ := by group
        _ = 1 := by rw [pow_six_eq_one_of_re_eq_half hre, hq4]; simp
    have hre2 : (2 * (q : ℍ[ℝ]).re) * (q : ℍ[ℝ]).re - 1 = 1 := by
      have h : ((q : ℍ[ℝ]) ^ 2).re = (1 : ℍ[ℝ]).re := congrArg (fun x : ℍ[ℝ] ↦ x.re)
        (show (q : ℍ[ℝ]) ^ 2 = 1 by rw [← SubmonoidClass.coe_pow, hq2, OneMemClass.coe_one])
      simpa [unitary_quat_sq] using h
    rcases hre with h | h <;> (rw [h] at hre2; norm_num at hre2)

/-- The normalizer of $\widetilde{A}_4$ in $\mathrm{SU}(2)$ equals $\widetilde{\Sigma}_4$. -/
theorem normalizer_binaryTetrahedralSU2 :
    Subgroup.normalizer (binaryTetrahedralSU2 : Set SU2) = binaryOctahedralSU2 := by
  refine le_antisymm ?_ binaryOctahedralSU2_le_normalizer_binaryTetrahedralSU2
  intro g hg; rw [← normalizer_binaryDihedralSubgroup_two, Subgroup.mem_normalizer_iff]; intro x
  have hpow : x ^ 4 = 1 ↔ (g * x * g⁻¹) ^ 4 = 1 := by
    rw [conj_pow]; exact ⟨fun h ↦ by rw [h]; group, fun h ↦ by
      calc x ^ 4 = g⁻¹ * (g * x ^ 4 * g⁻¹) * g := by group
        _ = 1 := by rw [h]; group⟩
  simp only [mem_q8_iff_mem_tet_pow_four]
  exact and_congr (Subgroup.mem_normalizer_iff.mp hg x) hpow

/-- The Weyl group $W_{\mathrm{SU}(2)}(\widetilde{A}_4)$ has cardinality $2$. -/
theorem natCard_binaryTetrahedralSU2_normalizerQuotient :
    Nat.card binaryTetrahedralSU2.normalizerQuotient = 2 :=
  natCard_normalizerQuotient_of_eq_two_mul binaryTetrahedralSU2_le_binaryOctahedralSU2
    normalizer_binaryTetrahedralSU2 (by
      rw [natCard_binaryOctahedralSU2, natCard_binaryTetrahedralSU2])

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SU}(2)}(\widetilde{A}_4) \simeq^* C_2$. -/
noncomputable def binaryTetrahedralNormalizerQuotientEquiv :
    binaryTetrahedralSU2.normalizerQuotient ≃* Multiplicative (ZMod 2) :=
  mulEquivZModTwoOfCardTwo natCard_binaryTetrahedralSU2_normalizerQuotient

private lemma pow_six_ne_one_of_mem_oct_diff_tet {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryOctahedralSubgroup)
    (hnt : q ∉ Quaternion.binaryTetrahedralSubgroup) : q ^ 6 ≠ 1 := by
  let f : Multiplicative (ZMod 2) → ℝ → ℕ :=
    fun c r ↦ if c ≠ 1 ∧ r ≠ 0 ∧ r ≠ Real.sqrt 2 / 2 ∧ r ≠ -Real.sqrt 2 / 2 then 1 else 0
  have hc1 : (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 :=
    fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
  have hsum0 : ∑ x : Quaternion.binaryOctahedralSubgroup,
      f (Quaternion.binaryOctahedralSignHom x) ((x.1 : ℍ[ℝ]).re) = 0 := by
    rw [Quaternion.sum_binaryOctahedralSubgroup_sign_re]
    simp [f, hc1, show (Multiplicative.ofAdd (0 : ZMod 2) : Multiplicative (ZMod 2)) = 1 from rfl]
  have hc_ne : Quaternion.binaryOctahedralSignHom ⟨q, hq⟩ ≠ 1 := fun h ↦ hnt (by
    have hker : ⟨q, hq⟩ ∈ Quaternion.binaryOctahedralSignHom.ker := h
    rwa [Quaternion.ker_binaryOctahedralSignHom, Subgroup.mem_subgroupOf] at hker)
  have hterm0 : f (Quaternion.binaryOctahedralSignHom ⟨q, hq⟩) ((q : ℍ[ℝ]).re) = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨q, hq⟩ : Quaternion.binaryOctahedralSubgroup))).trans hsum0.le)
  have hre : (q : ℍ[ℝ]).re = 0 ∨ (q : ℍ[ℝ]).re = Real.sqrt 2 / 2 ∨
      (q : ℍ[ℝ]).re = -Real.sqrt 2 / 2 := by
    by_contra hnot; push Not at hnot
    have h1 : f (Quaternion.binaryOctahedralSignHom ⟨q, hq⟩) ((q : ℍ[ℝ]).re) = 1 :=
      ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hc_ne, hnot.1, hnot.2.1, hnot.2.2⟩).elim
    omega
  intro hq6; have h2 := unitary_quat_sq q
  rcases hre with h | h | h
  · have hq2 : (q : ℍ[ℝ]) ^ 2 = -1 := by rw [h2, h]; ext <;> simp
    have h6 : ((q ^ 6 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := by
      rw [SubmonoidClass.coe_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hq2]
      ext <;> simp [pow_succ]
    have hre6 := congrArg (fun x : ℍ[ℝ] ↦ x.re) h6
    rw [hq6, OneMemClass.coe_one] at hre6; norm_num at hre6
  all_goals
    set r : ℝ := 2 * (q : ℍ[ℝ]).re
    have hr2 : r ^ 2 = 2 := by
      simp only [r, h]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hq4 : (q : ℍ[ℝ]) ^ 4 = -1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, sq, sub_mul, mul_sub, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
        show (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = (q : ℍ[ℝ]) ^ 2 from (sq _).symm, hr2, h2]
      ext <;> simp <;> ring
    have hq6' : -(r • (q : ℍ[ℝ]) - 1) = 1 := by
      have h' : ((q ^ 6 : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 := by rw [hq6, OneMemClass.coe_one]
      rwa [show (6 : ℕ) = 4 + 2 by rfl, pow_add, Submonoid.coe_mul, SubmonoidClass.coe_pow,
        SubmonoidClass.coe_pow, hq4, neg_one_mul, h2] at h'
    have hre6 : -(r * (q : ℍ[ℝ]).re - 1) = 1 := by
      simpa using congrArg (fun x : ℍ[ℝ] ↦ x.re) hq6'
    have hprod1 : r * (q : ℍ[ℝ]).re = 1 := by
      simp only [r, h]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

private lemma binaryTetrahedralSU2_eq_closure_pow_six :
    binaryTetrahedralSU2 = Subgroup.closure {x : SU2 | x ∈ binaryOctahedralSU2 ∧ x ^ 6 = 1} := by
  classical
  let S : Set SU2 := {x : SU2 | x ∈ binaryOctahedralSU2 ∧ x ^ 6 = 1}
  have hle : Subgroup.closure S ≤ binaryTetrahedralSU2 := by
    rw [Subgroup.closure_le]; rintro x ⟨hxO, hx6⟩; by_contra hnt
    have hq6 : Quaternion.unitaryEquivSpecialUnitaryGroup.symm x ^ 6 = 1 := by
      have h' := congrArg Quaternion.unitaryEquivSpecialUnitaryGroup.symm hx6
      rwa [map_pow, map_one] at h'
    exact pow_six_ne_one_of_mem_oct_diff_tet (mem_binaryOctahedralSU2_iff.mp hxO)
      (fun h ↦ hnt (mem_binaryTetrahedralSU2_iff.mpr h)) hq6
  have hS : ∀ x ∈ binaryTetrahedralSU2, x ∉ binaryDihedralSubgroup 2 → x ∈ Subgroup.closure S := by
    intro x hx hnq; apply Subgroup.subset_closure
    refine ⟨binaryTetrahedralSU2_le_binaryOctahedralSU2 hx, ?_⟩
    have hqQ : Quaternion.unitaryEquivSpecialUnitaryGroup.symm x ∉
        Quaternion.binaryDihedralUnitarySubgroup 2 := fun h ↦ hnq (by
      rwa [Quaternion.mem_binaryDihedralUnitarySubgroup_iff, MulEquiv.apply_symm_apply] at h)
    have hq6 := pow_six_eq_one_of_re_eq_half
      (re_of_mem_tet_diff_q8 (mem_binaryTetrahedralSU2_iff.mp hx) hqQ)
    rw [← MulEquiv.apply_symm_apply Quaternion.unitaryEquivSpecialUnitaryGroup x, ← map_pow,
      hq6, map_one]
  obtain ⟨t, ht_tet, ht_nq, _⟩ := exists_tet_orderThree_notMem_q8
  have ht_S := hS t ht_tet ht_nq
  have hrt_S := hS _ (mul_mem (binaryDihedralSubgroup_two_le_binaryTetrahedralSU2
    (binaryDihedralRotation_mem_binaryDihedralSubgroup 2)) ht_tet) fun h ↦ ht_nq (by
      simpa [mul_assoc] using
        mul_mem (inv_mem (binaryDihedralRotation_mem_binaryDihedralSubgroup 2)) h)
  have hst_S := hS _ (mul_mem (binaryDihedralSubgroup_two_le_binaryTetrahedralSU2
    (inv_mem (weylElement_mem_binaryDihedralSubgroup 2))) ht_tet) fun h ↦ ht_nq (by
      simpa [mul_assoc] using mul_mem (weylElement_mem_binaryDihedralSubgroup 2) h)
  have hq8_le : binaryDihedralSubgroup 2 ≤ Subgroup.closure S := by
    rw [binaryDihedralSubgroup_eq_closure 2, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨by simpa [mul_assoc] using mul_mem hrt_S (inv_mem ht_S),
      by simpa [mul_assoc] using mul_mem hst_S (inv_mem ht_S)⟩
  exact le_antisymm (fun x hx ↦
    if hxq : x ∈ binaryDihedralSubgroup 2 then hq8_le hxq else hS x hx hxq) hle

/-- The binary octahedral subgroup $\widetilde{\Sigma}_4$ is self-normalizing in
$\mathrm{SU}(2)$. -/
theorem normalizer_binaryOctahedralSU2 :
    Subgroup.normalizer (binaryOctahedralSU2 : Set SU2) = binaryOctahedralSU2 := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  rw [← normalizer_binaryTetrahedralSU2, Subgroup.mem_normalizer_iff]
  have hmap_le : ∀ k ∈ Subgroup.normalizer (binaryOctahedralSU2 : Set SU2),
      ∀ y ∈ binaryTetrahedralSU2, k * y * k⁻¹ ∈ binaryTetrahedralSU2 := fun k hk y hy ↦ by
    rw [binaryTetrahedralSU2_eq_closure_pow_six] at hy ⊢
    refine Subgroup.closure_induction (fun z ⟨hzO, hz6⟩ ↦ Subgroup.subset_closure
      ⟨(Subgroup.mem_normalizer_iff.mp hk z).mp hzO, by rw [conj_pow, hz6]; group⟩)
      (by simp) (fun _ _ _ _ ha hb ↦ by simpa [mul_assoc] using mul_mem ha hb)
      (fun _ _ ha ↦ by simpa [mul_assoc] using inv_mem ha) hy
  exact fun x ↦ ⟨hmap_le g hg x, fun hgx ↦ by
    simpa [mul_assoc] using hmap_le g⁻¹ (inv_mem hg) (g * x * g⁻¹) hgx⟩

/-- The Weyl group $W_{\mathrm{SU}(2)}(\widetilde{\Sigma}_4)$ is trivial. -/
theorem subsingleton_binaryOctahedralSU2_normalizerQuotient :
    Subsingleton binaryOctahedralSU2.normalizerQuotient :=
  subsingleton_normalizerQuotient_of_eq normalizer_binaryOctahedralSU2

private lemma conj_octahedralGen_icosahedralGen_notMem :
    Quaternion.octahedralGen * Quaternion.icosahedralGen * Quaternion.octahedralGen⁻¹ ∉
      Quaternion.binaryIcosahedralSubgroup := by
  intro hmem
  let q0 := Quaternion.octahedralGen * Quaternion.icosahedralGen * Quaternion.octahedralGen⁻¹
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq0 : (q0 : ℍ[ℝ]) = ⟨(Real.sqrt 5 - 1) / 4, (Real.sqrt 5 + 1) / 4, 0, 1 / 2⟩ := by
    ext <;>
      simp only [q0, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
        Quaternion.coe_octahedralGen, Quaternion.coe_icosahedralGen, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
        Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    · ring_nf; rw [hsq2]; ring
    · ring_nf; rw [hsq2]; ring
    · ring
    · ring_nf; rw [hsq2]; ring
  have hprod : q0 * Quaternion.icosahedralGen⁻¹ ∈ Quaternion.binaryIcosahedralSubgroup :=
    mul_mem hmem (inv_mem Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup)
  have hre : ((q0 * Quaternion.icosahedralGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 3 / 4 := by
    rw [Submonoid.coe_mul, hq0, ← Unitary.star_eq_inv, Unitary.coe_star,
      Quaternion.coe_icosahedralGen, Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  let f : ℝ → ℕ := fun r ↦ if r = 3 / 4 then 1 else 0
  have hz (r : ℝ) (hr : r ≠ 3 / 4) : f r = 0 := ite_eq_right_iff.mpr fun h ↦ (hr h).elim
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsum0 : ∑ g : Quaternion.binaryIcosahedralSubgroup, f ((g.1 : ℍ[ℝ]).re) = 0 := by
    rw [Quaternion.sum_binaryIcosahedralSubgroup_re,
      hz 1 (by norm_num), hz (-1) (by norm_num), hz 0 (by norm_num),
      hz (1 / 2) (by norm_num), hz (-1 / 2) (by norm_num),
      hz ((1 + Real.sqrt 5) / 4) (by nlinarith), hz (-((1 + Real.sqrt 5) / 4)) (by nlinarith),
      hz ((Real.sqrt 5 - 1) / 4) (by nlinarith), hz (-((Real.sqrt 5 - 1) / 4)) (by nlinarith)]
    norm_num
  have hterm0 : f (((q0 * Quaternion.icosahedralGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re) = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨q0 * Quaternion.icosahedralGen⁻¹, hprod⟩ :
        Quaternion.binaryIcosahedralSubgroup))).trans hsum0.le)
  have h1 : f (((q0 * Quaternion.icosahedralGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ (h hre).elim
  omega

/-- The binary icosahedral subgroup $\widetilde{A}_5 = 2I$ is self-normalizing in
$\mathrm{SU}(2)$. -/
theorem normalizer_binaryIcosahedralSU2 :
    Subgroup.normalizer (binaryIcosahedralSU2 : Set SU2) = binaryIcosahedralSU2 := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  have hp2 : Nat.Prime 2 := by decide
  let _ : Fact (Nat.Prime 2) := ⟨hp2⟩
  let Q0sub : Subgroup binaryIcosahedralSU2 :=
    (binaryDihedralSubgroup 2).subgroupOf binaryIcosahedralSU2
  have hQ0_card : Nat.card Q0sub = 8 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      binaryDihedralSubgroup_two_le_binaryIcosahedralSU2).toEquiv, natCard_binaryDihedralSubgroup]
  have hfact : (Nat.card binaryIcosahedralSU2).factorization 2 = 3 := by
    rw [natCard_binaryIcosahedralSU2, show (120 : ℕ) = 2 ^ 3 * 15 by rfl,
      Nat.factorization_mul (by decide) (by decide), hp2.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15)]
  let Q0 : Sylow 2 binaryIcosahedralSU2 := Sylow.ofCard Q0sub (by rw [hQ0_card, hfact]; norm_num)
  let α : MulAut binaryIcosahedralSU2 :=
    { toFun := fun x ↦ ⟨g * x.1 * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg x.1).mp x.2⟩
      invFun := fun x ↦ ⟨g⁻¹ * x.1 * g,
        by simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hg) x.1).mp x.2⟩
      left_inv := fun _ ↦ Subtype.ext (by group)
      right_inv := fun _ ↦ Subtype.ext (by group)
      map_mul' := fun x y ↦ Subtype.ext (by
        change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group) }
  let Q1sub : Subgroup binaryIcosahedralSU2 := Q0sub.map α.toMonoidHom
  have hQ1_card : Nat.card Q1sub = 8 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective Q0sub α.toMonoidHom α.injective).symm.toEquiv,
      hQ0_card]
  let Q1 : Sylow 2 binaryIcosahedralSU2 := Sylow.ofCard Q1sub (by rw [hQ1_card, hfact]; norm_num)
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq binaryIcosahedralSU2 Q1 Q0
  have hhg_norm : h.1 * g ∈ Subgroup.normalizer (binaryDihedralSubgroup 2 : Set SU2) := by
    have hconj_le : ∀ x ∈ binaryDihedralSubgroup 2,
        (h.1 * g) * x * (h.1 * g)⁻¹ ∈ binaryDihedralSubgroup 2 := fun x hx ↦ by
      let xI : binaryIcosahedralSU2 := ⟨x, binaryDihedralSubgroup_two_le_binaryIcosahedralSU2 hx⟩
      have hmem : ConjAct.toConjAct h • α xI ∈ (h • Q1 : Sylow 2 binaryIcosahedralSU2) :=
        Subgroup.smul_mem_pointwise_smul (α xI) (ConjAct.toConjAct h)
          (Q1 : Subgroup binaryIcosahedralSU2) (Subgroup.mem_map.mpr ⟨xI, hx, rfl⟩)
      rw [hh] at hmem
      have hmem' : ((ConjAct.toConjAct h • α xI : binaryIcosahedralSU2) : SU2) ∈
          binaryDihedralSubgroup 2 := hmem
      simpa [ConjAct.toConjAct_smul, α, mul_assoc] using hmem'
    have hmap_eq : (binaryDihedralSubgroup 2).map (MulAut.conj (h.1 * g)).toMonoidHom =
        binaryDihedralSubgroup 2 := Subgroup.eq_of_le_of_card_ge
      (by rintro _ ⟨x, hx, rfl⟩; exact hconj_le x hx)
      (Nat.card_congr (Subgroup.equivMapOfInjective (binaryDihedralSubgroup 2)
        (MulAut.conj (h.1 * g)).toMonoidHom (MulAut.conj (h.1 * g)).injective).symm.toEquiv).ge
    exact Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨hconj_le x, fun hgx ↦
      let ⟨y, hy, hyx⟩ := hmap_eq ▸ hgx; (MulAut.conj (h.1 * g)).injective hyx ▸ hy⟩
  rw [normalizer_binaryDihedralSubgroup_two] at hhg_norm
  rcases Quaternion.mem_binaryOctahedralSubgroup_iff.mp
      (mem_binaryOctahedralSU2_iff.mp hhg_norm) with htet | hcos
  · simpa [mul_assoc] using mul_mem (inv_mem h.2)
      (binaryTetrahedralSU2_le_binaryIcosahedralSU2 (mem_binaryTetrahedralSU2_iff.mpr htet))
  · have hcos_SU2 : (h.1 * g) * octahedralGenSU2⁻¹ ∈ binaryTetrahedralSU2 := by
      rw [mem_binaryTetrahedralSU2_iff, map_mul, map_inv, octahedralGenSU2_def,
        MulEquiv.symm_apply_apply]; exact hcos
    have hoct_normI : octahedralGenSU2 ∈ Subgroup.normalizer (binaryIcosahedralSU2 : Set SU2) := by
      have h1 : (h.1 * g) * octahedralGenSU2⁻¹ ∈
          Subgroup.normalizer (binaryIcosahedralSU2 : Set SU2) :=
        Subgroup.le_normalizer (binaryTetrahedralSU2_le_binaryIcosahedralSU2 hcos_SU2)
      simpa [mul_assoc] using mul_mem (inv_mem h1) (mul_mem (Subgroup.le_normalizer h.2) hg)
    have hconj_SU2 : octahedralGenSU2 * icosahedralGenSU2 * octahedralGenSU2⁻¹ ∈
        binaryIcosahedralSU2 :=
      (Subgroup.mem_normalizer_iff.mp hoct_normI _).mp icosahedralGenSU2_mem_binaryIcosahedralSU2
    rw [mem_binaryIcosahedralSU2_iff, map_mul, map_mul, map_inv, octahedralGenSU2_def,
      icosahedralGenSU2_def, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at hconj_SU2
    exact False.elim (conj_octahedralGen_icosahedralGen_notMem hconj_SU2)

/-- The Weyl group $W_{\mathrm{SU}(2)}(\widetilde{A}_5)$ is trivial. -/
theorem subsingleton_binaryIcosahedralSU2_normalizerQuotient :
    Subsingleton binaryIcosahedralSU2.normalizerQuotient :=
  subsingleton_normalizerQuotient_of_eq normalizer_binaryIcosahedralSU2

end SU2PolyhedralNormalizers

section SO3TorusCyclicDihedral

/-- Canonical injective circle homomorphism $S^1 \hookrightarrow \mathrm{SO}(3)$ parametrizing
`Matrix.specialOrthogonalThreeTorus` as block rotations around the $z$-axis. -/
noncomputable def so3TorusHom : Circle →* specialOrthogonalGroup (Fin 3) ℝ := so3TorusAux

/-- Entrywise matrix evaluation of `Matrix.so3TorusHom`. -/
@[simp, grind =]
theorem coe_so3TorusHom (z : Circle) :
    (so3TorusHom z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1] := by rfl

/-- `Matrix.so3TorusHom` is injective. -/
theorem so3TorusHom_injective : Function.Injective so3TorusHom := fun _ _ h ↦
  Circle.ext (Complex.ext
    (by simpa [coe_so3TorusHom] using congrFun (congrFun (congrArg Subtype.val h) 0) 0)
    (by simpa [coe_so3TorusHom] using congrFun (congrFun (congrArg Subtype.val h) 0) 1))

/-- On the maximal torus of $\mathrm{SU}(2)$, `TauCeti.SU2.toSO3` squares the circle parameter. -/
theorem toSO3_torusHom (z : Circle) : toSO3 (torusHom z) = so3TorusHom (z ^ 2) := toSO3_torusAux z

/-- The canonical maximal torus `Matrix.specialOrthogonalThreeTorus` of $\mathrm{SO}(3)$ equals
`torus.map toSO3`. -/
theorem specialOrthogonalThreeTorus_eq_map_su2Torus :
    specialOrthogonalThreeTorus = torus.map toSO3 := by
  refine le_antisymm ?_ ?_
  · intro R hR; obtain ⟨g, rfl⟩ := toSO3_surjective R
    refine ⟨g, mem_torus_iff.mpr ?_, rfl⟩
    have h22 : (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 :=
      (mem_specialOrthogonalThreeTorus_iff _).mp hR
    have hp := congrFun (pauliRotation_mulVec_single_two (U := Submonoid.inclusion
      specialUnitaryGroup_le_unitaryGroup g)) 2
    have hsingle : (pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g) *ᵥ
        Pi.single 2 1) 2 = (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 := by
      simp [coe_toSO3, mulVec, dotProduct, Fin.sum_univ_three]
    simp only [hsingle, h22, cons_val_two, Submonoid.coe_inclusion, vecHead, vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, cons_val_one, cons_val_zero] at hp
    have hnorm0 : Complex.normSq (g.1 0 0) = 1 := by linarith
    have hrow : Complex.normSq (g.1 0 0) + Complex.normSq (g.1 0 1) = 1 := by
      have hu := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff.mp g.2.1) 0) 0)
      simpa [Matrix.mul_apply, star_apply, Complex.star_def, Fin.sum_univ_two,
        Complex.normSq_apply, sq] using hu
    have hcol : Complex.normSq (g.1 0 0) + Complex.normSq (g.1 1 0) = 1 := by
      have hu := congrArg Complex.re (congrFun (congrFun (mem_unitaryGroup_iff'.mp g.2.1) 0) 0)
      simpa [Matrix.mul_apply, star_apply, Complex.star_def, Fin.sum_univ_two,
        Complex.normSq_apply, sq] using hu
    have hg01 : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hg10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hg01 | exact hg10
  · rintro _ ⟨g, hg, rfl⟩; obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hg
    rw [toSO3_torusHom, mem_specialOrthogonalThreeTorus_iff, coe_so3TorusHom]; simp

/-- Canonical group isomorphism $S^1 \simeq^* T_{\mathrm{SO}(3)}$. -/
noncomputable def so3TorusEquiv : Circle ≃* specialOrthogonalThreeTorus :=
  MulEquiv.ofBijective
    (so3TorusHom.codRestrict specialOrthogonalThreeTorus fun z ↦
      (mem_specialOrthogonalThreeTorus_iff _).mpr (by simp))
    ⟨fun _ _ h ↦ so3TorusHom_injective (congrArg Subtype.val h), fun ⟨_, hR⟩ ↦ by
      rw [specialOrthogonalThreeTorus_eq_map_su2Torus] at hR
      obtain ⟨g, hg, rfl⟩ := hR; obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp hg
      exact ⟨z ^ 2, Subtype.ext (toSO3_torusHom z).symm⟩⟩

/-- Matrix evaluation of `Matrix.so3TorusEquiv`. -/
@[simp, grind =]
theorem coe_so3TorusEquiv_apply (z : Circle) :
    (so3TorusEquiv z : specialOrthogonalGroup (Fin 3) ℝ) = so3TorusHom z := by rfl

/-- `Matrix.specialOrthogonalThreeTorus` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_specialOrthogonalThreeTorus :
    IsClosed (specialOrthogonalThreeTorus : Set (specialOrthogonalGroup (Fin 3) ℝ)) := by
  rw [specialOrthogonalThreeTorus_eq_map_su2Torus]
  have htor : IsClosed (torus : Set SU2) := by
    have : (torus : Set SU2) = Set.range torusHom := by ext g; exact mem_torus_iff_exists_torusHom
    rw [this]; exact (isCompact_range continuous_torusHom).isClosed
  exact Subgroup.isClosed_map htor.isCompact toSO3 continuous_toSO3

/-- Normalizer of the maximal torus in $\mathrm{SO}(3)$: `pin2Subgroup.map toSO3`
($\cong \mathrm{O}(2)$). -/
noncomputable def so3TorusNormalizer : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  pin2Subgroup.map toSO3

/-- Unfolding characterization of `Matrix.so3TorusNormalizer`. -/
theorem so3TorusNormalizer_def : so3TorusNormalizer = pin2Subgroup.map toSO3 := by rfl

private lemma so3V4Axis_one_mem_so3TorusNormalizer : so3V4Axis 1 ∈ so3TorusNormalizer :=
  ⟨weylElement, weylElement_mem_pin2Subgroup, toSO3_weylElement⟩

private lemma so3V4Axis_one_mul_so3TorusHom (z : Circle) :
    so3V4Axis 1 * so3TorusHom z = so3TorusHom z⁻¹ * so3V4Axis 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [-map_inv, so3V4Axis]

private lemma so3TorusHom_mul_so3V4Axis_one (z : Circle) :
    so3TorusHom z * so3V4Axis 1 = so3V4Axis 1 * so3TorusHom z⁻¹ := by
  rw [← inv_inv z, ← so3V4Axis_one_mul_so3TorusHom, inv_inv]

/-- Membership in `Matrix.so3TorusNormalizer`: $R_{2,2} = 1$ or $R_{2,2} = -1$. -/
@[simp, grind =]
theorem mem_so3TorusNormalizer_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ so3TorusNormalizer ↔
      (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 ∨ (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = -1 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases mem_pin2Subgroup_iff.mp hg with htor | hcos
    · exact Or.inl ((mem_specialOrthogonalThreeTorus_iff _).mp
        (specialOrthogonalThreeTorus_eq_map_su2Torus ▸ ⟨g, htor, rfl⟩))
    · right; obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp hcos
      rw [show g = weylElement * torusHom z by
          calc g = weylElement * (weylElement⁻¹ * g) := by group
            _ = weylElement * torusHom z := by rw [hz], map_mul, toSO3_weylElement, toSO3_torusHom]
      simp [-map_pow, so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three]
  · rintro (h1 | hm1)
    · exact Subgroup.map_mono torus_le_pin2Subgroup
        (specialOrthogonalThreeTorus_eq_map_su2Torus ▸ h1)
    · have hprod : so3V4Axis 1 * R ∈ specialOrthogonalThreeTorus := by
        rw [mem_specialOrthogonalThreeTorus_iff]
        change ((so3V4Axis 1 : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 = 1
        simp [so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three, hm1]
      have h := mul_mem so3V4Axis_one_mem_so3TorusNormalizer
        (Subgroup.map_mono torus_le_pin2Subgroup
          (specialOrthogonalThreeTorus_eq_map_su2Torus ▸ hprod))
      rwa [← mul_assoc, so3V4Axis_sq, one_mul] at h

/-- `Matrix.so3TorusNormalizer` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_so3TorusNormalizer :
    IsClosed (so3TorusNormalizer : Set (specialOrthogonalGroup (Fin 3) ℝ)) :=
  so3TorusNormalizer_def ▸
    Subgroup.isClosed_map isClosed_pin2Subgroup.isCompact toSO3 continuous_toSO3

/-- `Matrix.specialOrthogonalThreeTorus` is contained in `Matrix.so3TorusNormalizer`. -/
theorem specialOrthogonalThreeTorus_le_so3TorusNormalizer :
    specialOrthogonalThreeTorus ≤ so3TorusNormalizer := by
  rw [specialOrthogonalThreeTorus_eq_map_su2Torus, so3TorusNormalizer_def]
  exact Subgroup.map_mono torus_le_pin2Subgroup

/-- The normalizer of `Matrix.specialOrthogonalThreeTorus` in $\mathrm{SO}(3)$ is
`Matrix.so3TorusNormalizer`. -/
theorem normalizer_specialOrthogonalThreeTorus :
    Subgroup.normalizer (specialOrthogonalThreeTorus : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      so3TorusNormalizer := by
  rw [specialOrthogonalThreeTorus_eq_map_su2Torus, normalizer_map_toSO3 (torusHom_mem_torus (-1)),
    normalizer_su2Torus_eq_pin2Subgroup, so3TorusNormalizer_def]

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SO}(3)}(T_{\mathrm{SO}(3)}) \simeq^* C_2$. -/
noncomputable def so3TorusNormalizerQuotientEquiv :
    specialOrthogonalThreeTorus.normalizerQuotient ≃* Multiplicative (ZMod 2) :=
  (Subgroup.normalizerQuotientCongr specialOrthogonalThreeTorus_eq_map_su2Torus).trans
    ((normalizerQuotientMapToSO3Equiv (torusHom_mem_torus (-1))).trans
      su2TorusNormalizerQuotientEquiv)

/-- `Matrix.so3TorusNormalizer` ($\cong \mathrm{O}(2)$) is self-normalizing in $\mathrm{SO}(3)$. -/
theorem normalizer_so3TorusNormalizer :
    Subgroup.normalizer (so3TorusNormalizer : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      so3TorusNormalizer := by
  rw [so3TorusNormalizer_def, normalizer_map_toSO3 torusHom_neg_one_mem_pin2Subgroup,
    normalizer_pin2Subgroup]

/-- The Weyl group $W_{\mathrm{SO}(3)}(\mathrm{O}(2))$ is trivial. -/
theorem subsingleton_so3TorusNormalizer_normalizerQuotient :
    Subsingleton so3TorusNormalizer.normalizerQuotient :=
  subsingleton_normalizerQuotient_of_eq normalizer_so3TorusNormalizer

private lemma zmod_toCircle_two_mul_sq (n : ℕ) [NeZero n] (k : ℕ) :
    ZMod.toCircle (k : ZMod (2 * n)) ^ 2 = ZMod.toCircle (k : ZMod n) := by
  apply Subtype.ext
  rw [Circle.coe_pow, sq, ZMod.toCircle_natCast, ZMod.toCircle_natCast, ← Complex.exp_add]
  congr 1; have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); push_cast; field_simp; ring

/-- The cyclic rotation subgroup $C_n \le T_{\mathrm{SO}(3)}$ of order $n$ ($n \ge 1$). -/
noncomputable def so3CyclicSubgroup (n : ℕ) [NeZero n] :
    Subgroup (specialOrthogonalGroup (Fin 3) ℝ) := (su2CyclicSubgroup (2 * n)).map toSO3

/-- Unfolding characterization of `Matrix.so3CyclicSubgroup`. -/
theorem so3CyclicSubgroup_def (n : ℕ) [NeZero n] :
    so3CyclicSubgroup n = (su2CyclicSubgroup (2 * n)).map toSO3 := by rfl

/-- Membership criterion for `Matrix.so3CyclicSubgroup`. -/
@[simp, grind =]
theorem mem_so3CyclicSubgroup_iff (n : ℕ) [NeZero n] {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ so3CyclicSubgroup n ↔ ∃ j : ZMod n, so3TorusHom (ZMod.toCircle j) = R := by
  rw [so3CyclicSubgroup_def, Subgroup.mem_map]; constructor
  · rintro ⟨g, hg, rfl⟩; obtain ⟨k, rfl⟩ := (mem_su2CyclicSubgroup_iff (2 * n)).mp hg
    exact ⟨(k.val : ZMod n), by
      rw [toSO3_torusHom, ← zmod_toCircle_two_mul_sq n k.val, ZMod.natCast_zmod_val]⟩
  · rintro ⟨j, rfl⟩; exact ⟨torusHom (ZMod.toCircle (j.val : ZMod (2 * n))),
      (mem_su2CyclicSubgroup_iff (2 * n)).mpr ⟨_, rfl⟩, by
      rw [toSO3_torusHom, zmod_toCircle_two_mul_sq n j.val, ZMod.natCast_zmod_val]⟩

/-- Canonical isomorphism `Multiplicative (ZMod n) ≃* so3CyclicSubgroup n`. -/
noncomputable def so3CyclicSubgroupEquiv (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) ≃* so3CyclicSubgroup n :=
  MulEquiv.ofBijective
    ((so3TorusHom.comp (ZMod.toCircle (N := n)).toMonoidHom).codRestrict (so3CyclicSubgroup n)
      fun j ↦ (mem_so3CyclicSubgroup_iff n).mpr ⟨j.toAdd, rfl⟩)
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective
        (ZMod.injective_toCircle (so3TorusHom_injective (congrArg Subtype.val h))),
     fun ⟨_, hR⟩ ↦ let ⟨j, hj⟩ := (mem_so3CyclicSubgroup_iff n).mp hR
       ⟨Multiplicative.ofAdd j, Subtype.ext hj⟩⟩

/-- `Matrix.so3CyclicSubgroup n` is finite for every nonzero $n$. -/
instance instFiniteSO3CyclicSubgroup (n : ℕ) [NeZero n] : Finite (so3CyclicSubgroup n) :=
  Finite.of_equiv _ (so3CyclicSubgroupEquiv n).toEquiv

/-- `Matrix.so3CyclicSubgroup n` is a cyclic group. -/
instance instIsCyclicSO3CyclicSubgroup (n : ℕ) [NeZero n] : IsCyclic (so3CyclicSubgroup n) :=
  isCyclic_of_surjective
    (so3CyclicSubgroupEquiv n).toMonoidHom (so3CyclicSubgroupEquiv n).surjective

/-- `Matrix.so3CyclicSubgroup n` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_so3CyclicSubgroup (n : ℕ) [NeZero n] :
    IsClosed (so3CyclicSubgroup n : Set (specialOrthogonalGroup (Fin 3) ℝ)) :=
  isClosed_of_finite_so3

/-- Exact cardinality $|C_n| = n$ in $\mathrm{SO}(3)$. -/
theorem natCard_so3CyclicSubgroup (n : ℕ) [NeZero n] : Nat.card (so3CyclicSubgroup n) = n := by
  rw [← Nat.card_congr (so3CyclicSubgroupEquiv n).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- `Matrix.so3CyclicSubgroup n` is contained in `Matrix.specialOrthogonalThreeTorus`. -/
theorem so3CyclicSubgroup_le_specialOrthogonalThreeTorus (n : ℕ) [NeZero n] :
    so3CyclicSubgroup n ≤ specialOrthogonalThreeTorus := by
  rw [so3CyclicSubgroup_def, specialOrthogonalThreeTorus_eq_map_su2Torus]
  exact Subgroup.map_mono (su2CyclicSubgroup_le_torus (2 * n))

/-- For $n \ge 2$, the normalizer of $C_n$ in $\mathrm{SO}(3)$ is `Matrix.so3TorusNormalizer`. -/
theorem normalizer_so3CyclicSubgroup (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Subgroup.normalizer (so3CyclicSubgroup n : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      so3TorusNormalizer := by
  rw [so3CyclicSubgroup_def,
    normalizer_map_toSO3 (torusHom_neg_one_mem_su2CyclicSubgroup_two_mul n),
    normalizer_su2CyclicSubgroup (2 * n) (by omega), so3TorusNormalizer_def]

private lemma exists_so3TorusNormalizer_form (R : so3TorusNormalizer) :
    (∃ z : Circle, R.1 = so3TorusHom z) ∨ (∃ z : Circle, R.1 = so3V4Axis 1 * so3TorusHom z) := by
  obtain ⟨g, hg, hgR⟩ := R.2
  rcases mem_pin2Subgroup_iff.mp hg with htor | hcos
  · obtain ⟨z, rfl⟩ := mem_torus_iff_exists_torusHom.mp htor
    exact Or.inl ⟨z ^ 2, hgR.symm.trans (toSO3_torusHom z)⟩
  · obtain ⟨z, hz⟩ := mem_torus_iff_exists_torusHom.mp hcos
    refine Or.inr ⟨z ^ 2, ?_⟩
    rw [← hgR, show g = weylElement * torusHom z by
        calc g = weylElement * (weylElement⁻¹ * g) := by group
          _ = weylElement * torusHom z := by rw [hz], map_mul, toSO3_weylElement, toSO3_torusHom]

private noncomputable def so3NormAngle (R : so3TorusNormalizer) : Circle :=
  ⟨⟨(R.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 * (R.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0,
      (R.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 * (R.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1⟩,
    mem_sphere_zero_iff_norm.mpr (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      rcases exists_so3TorusNormalizer_form R with ⟨z, hz⟩ | ⟨z, hz⟩ <;>
        have hns : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using Circle.normSq_coe z
      · simp [hz, coe_so3TorusHom, hns]
      · simp [hz, so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three, hns])⟩

private noncomputable def so3TorusNormalizerFun (n : ℕ) (R : so3TorusNormalizer) :
    so3TorusNormalizer := by
  classical
  exact if (R.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 then
    ⟨so3TorusHom (so3NormAngle R ^ n), specialOrthogonalThreeTorus_le_so3TorusNormalizer
      ((mem_specialOrthogonalThreeTorus_iff _).mpr (by simp [-map_pow]))⟩
  else
    ⟨so3V4Axis 1 * so3TorusHom (so3NormAngle R ^ n), mul_mem so3V4Axis_one_mem_so3TorusNormalizer
      (specialOrthogonalThreeTorus_le_so3TorusNormalizer
        ((mem_specialOrthogonalThreeTorus_iff _).mpr (by simp [-map_pow])))⟩

private lemma so3TorusNormalizerFun_torus (n : ℕ) {R : so3TorusNormalizer} {z : Circle}
    (hz : R.1 = so3TorusHom z) : (so3TorusNormalizerFun n R).1 = so3TorusHom (z ^ n) := by
  have h22 : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by simp [hz]
  have ha : so3NormAngle R = z := by apply Circle.ext; apply Complex.ext <;> simp [so3NormAngle, hz]
  simp only [so3TorusNormalizerFun, h22, ↓reduceIte, ha]

private lemma so3TorusNormalizerFun_flip (n : ℕ) {R : so3TorusNormalizer} {z : Circle}
    (hz : R.1 = so3V4Axis 1 * so3TorusHom z) :
    (so3TorusNormalizerFun n R).1 = so3V4Axis 1 * so3TorusHom (z ^ n) := by
  have hne : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ≠ 1 := by
    simp [hz, so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have ha : so3NormAngle R = z := by
    apply Circle.ext; apply Complex.ext <;>
      simp [so3NormAngle, hz, so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [so3TorusNormalizerFun, hne, ↓reduceIte, ha]

private noncomputable def so3TorusNormalizerMap (n : ℕ) :
    so3TorusNormalizer →* so3TorusNormalizer where
  toFun := so3TorusNormalizerFun n
  map_one' := Subtype.ext <| by
    rw [so3TorusNormalizerFun_torus n (map_one so3TorusHom).symm, one_pow, map_one]; rfl
  map_mul' a b := Subtype.ext <| by
    rcases exists_so3TorusNormalizer_form a with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rcases exists_so3TorusNormalizer_form b with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [so3TorusNormalizerFun_torus n (by change a.1 * b.1 = _; rw [hu, hv, map_mul]),
        Submonoid.coe_mul, so3TorusNormalizerFun_torus n hu,
        so3TorusNormalizerFun_torus n hv, mul_pow, map_mul]
    · have hab : (a * b).1 = so3V4Axis 1 * so3TorusHom (u⁻¹ * v) := by
        change a.1 * b.1 = _
        rw [hu, hv, ← mul_assoc, so3TorusHom_mul_so3V4Axis_one, mul_assoc, map_mul]
      rw [so3TorusNormalizerFun_flip n hab, Submonoid.coe_mul, so3TorusNormalizerFun_torus n hu,
        so3TorusNormalizerFun_flip n hv, mul_pow, inv_pow, ← mul_assoc,
        so3TorusHom_mul_so3V4Axis_one, mul_assoc, map_mul]
    · rw [so3TorusNormalizerFun_flip n (by
          change a.1 * b.1 = _; rw [hu, hv, mul_assoc, map_mul]),
        Submonoid.coe_mul, so3TorusNormalizerFun_flip n hu,
        so3TorusNormalizerFun_torus n hv, mul_pow, mul_assoc, map_mul]
    · have hab : (a * b).1 = so3TorusHom (u⁻¹ * v) := by
        change a.1 * b.1 = _
        rw [hu, hv, mul_assoc, ← mul_assoc (so3TorusHom u), so3TorusHom_mul_so3V4Axis_one]
        simp only [← mul_assoc, so3V4Axis_sq, one_mul, map_mul]
      rw [so3TorusNormalizerFun_torus n hab, Submonoid.coe_mul, so3TorusNormalizerFun_flip n hu,
        so3TorusNormalizerFun_flip n hv, mul_pow, inv_pow, mul_assoc,
        ← mul_assoc (so3TorusHom (u ^ n)), so3TorusHom_mul_so3V4Axis_one]
      simp only [← mul_assoc, so3V4Axis_sq, one_mul, map_mul]

/-- For $n \ge 2$, the Weyl group $W_{\mathrm{SO}(3)}(C_n) = \mathrm{O}(2) / C_n$ is isomorphic
to $\mathrm{O}(2)$ (`Matrix.so3TorusNormalizer`). -/
noncomputable def so3CyclicNormalizerQuotientEquiv (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (so3CyclicSubgroup n).normalizerQuotient ≃* so3TorusNormalizer := by
  have hsurj : Function.Surjective (so3TorusNormalizerMap n) := fun y ↦ by
    rcases exists_so3TorusNormalizer_form y with ⟨z, hz⟩ | ⟨z, hz⟩ <;>
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective z <;>
      have hun : Circle.exp (θ / n) ^ n = z := by
        rw [← hθ, ← Circle.exp_nsmul, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    · refine ⟨⟨so3TorusHom (Circle.exp (θ / n)), specialOrthogonalThreeTorus_le_so3TorusNormalizer
        ((mem_specialOrthogonalThreeTorus_iff _).mpr (by simp))⟩,
        Subtype.ext ((so3TorusNormalizerFun_torus n rfl).trans (by rw [hun, hz]))⟩
    · refine ⟨⟨so3V4Axis 1 * so3TorusHom (Circle.exp (θ / n)),
        mul_mem so3V4Axis_one_mem_so3TorusNormalizer
          (specialOrthogonalThreeTorus_le_so3TorusNormalizer
            ((mem_specialOrthogonalThreeTorus_iff _).mpr (by simp)))⟩,
        Subtype.ext ((so3TorusNormalizerFun_flip n rfl).trans (by rw [hun, hz]))⟩
  have hker :
      (so3TorusNormalizerMap n).ker = (so3CyclicSubgroup n).subgroupOf so3TorusNormalizer := by
    ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, OneMemClass.coe_one]
    rcases exists_so3TorusNormalizer_form x with ⟨z, hz⟩ | ⟨z, hz⟩
    · change (so3TorusNormalizerFun n x).1 = 1 ↔ _
      rw [so3TorusNormalizerFun_torus n hz, ← map_one so3TorusHom, so3TorusHom_injective.eq_iff,
        hz, mem_so3CyclicSubgroup_iff]
      refine ⟨fun hpow ↦ let ⟨j, hj⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one hpow; ⟨j, hj ▸ rfl⟩,
        fun ⟨j, hj⟩ ↦ ?_⟩
      rw [← so3TorusHom_injective hj, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    · change (so3TorusNormalizerFun n x).1 = 1 ↔ _
      rw [so3TorusNormalizerFun_flip n hz]; refine iff_of_false (fun h1 ↦ ?_) (fun hmem ↦ ?_)
      · have h22 := congrFun (congrFun (congrArg Subtype.val h1) 2) 2
        simp [-map_pow, so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three] at h22; norm_num at h22
      · have h22 := (mem_specialOrthogonalThreeTorus_iff _).mp
          (so3CyclicSubgroup_le_specialOrthogonalThreeTorus n hmem)
        simp [hz, so3V4Axis, Matrix.mul_apply, Fin.sum_univ_three] at h22; norm_num at h22
  have hcongr : (so3CyclicSubgroup n).normalizerQuotient ≃*
      so3TorusNormalizer ⧸ (so3TorusNormalizerMap n).ker :=
    QuotientGroup.congr _ _ (MulEquiv.subgroupCongr (normalizer_so3CyclicSubgroup n hn)) (by
      rw [hker]; ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
        fun hy ↦ ⟨⟨y.1, (normalizer_so3CyclicSubgroup n hn).symm ▸ y.2⟩, hy, rfl⟩⟩)
  exact hcongr.trans (QuotientGroup.quotientKerEquivOfSurjective (so3TorusNormalizerMap n) hsurj)

/-- The dihedral subgroup $D_n \le \mathrm{O}(2) \le \mathrm{SO}(3)$ of order $2n$ ($n \ge 1$). -/
noncomputable def so3DihedralSubgroup (n : ℕ) [NeZero n] :
    Subgroup (specialOrthogonalGroup (Fin 3) ℝ) := (binaryDihedralSubgroup n).map toSO3

/-- Unfolding characterization of `Matrix.so3DihedralSubgroup`. -/
theorem so3DihedralSubgroup_def (n : ℕ) [NeZero n] :
    so3DihedralSubgroup n = (binaryDihedralSubgroup n).map toSO3 := by rfl

/-- Membership criterion for `Matrix.so3DihedralSubgroup`. -/
theorem mem_so3DihedralSubgroup_iff (n : ℕ) [NeZero n] {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ so3DihedralSubgroup n ↔ ∃ j : ZMod n, R = so3TorusHom (ZMod.toCircle j) ∨
      R = toSO3 weylElement * so3TorusHom (ZMod.toCircle j) := by
  rw [so3DihedralSubgroup_def, Subgroup.mem_map]; constructor
  · rintro ⟨g, hg, rfl⟩; obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp
      (binaryDihedralSubgroup_eq_range n ▸ hg)
    cases x with
    | a k => exact ⟨(k.val : ZMod n), Or.inl (by
        rw [binaryDihedralHom_a, toSO3_torusHom, ← zmod_toCircle_two_mul_sq n k.val,
          ZMod.natCast_zmod_val])⟩
    | xa k => exact ⟨(k.val : ZMod n), Or.inr (by
        rw [binaryDihedralHom_xa, map_mul, toSO3_weylElement_inv, toSO3_weylElement,
          toSO3_torusHom, ← zmod_toCircle_two_mul_sq n k.val, ZMod.natCast_zmod_val])⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨binaryDihedralHom n (.a (j.val : ZMod (2 * n))),
        binaryDihedralHom_mem_binaryDihedralSubgroup n _, by
        rw [binaryDihedralHom_a, toSO3_torusHom, zmod_toCircle_two_mul_sq n j.val,
          ZMod.natCast_zmod_val]⟩
    · exact ⟨binaryDihedralHom n (.xa (j.val : ZMod (2 * n))),
        binaryDihedralHom_mem_binaryDihedralSubgroup n _, by
        rw [binaryDihedralHom_xa, map_mul, toSO3_weylElement_inv, toSO3_weylElement, toSO3_torusHom,
          zmod_toCircle_two_mul_sq n j.val, ZMod.natCast_zmod_val]⟩

/-- `Matrix.so3DihedralSubgroup n` is finite for every nonzero $n$. -/
instance instFiniteSO3DihedralSubgroup (n : ℕ) [NeZero n] : Finite (so3DihedralSubgroup n) :=
  finite_map_toSO3

/-- `Matrix.so3DihedralSubgroup n` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_so3DihedralSubgroup (n : ℕ) [NeZero n] :
    IsClosed (so3DihedralSubgroup n : Set (specialOrthogonalGroup (Fin 3) ℝ)) :=
  isClosed_of_finite_so3

/-- Exact cardinality $|D_n| = 2n$ in $\mathrm{SO}(3)$. -/
theorem natCard_so3DihedralSubgroup (n : ℕ) [NeZero n] :
    Nat.card (so3DihedralSubgroup n) = 2 * n := by
  have h := natCard_map_toSO3 (torusHom_neg_one_mem_binaryDihedralSubgroup n)
  rw [← so3DihedralSubgroup_def, natCard_binaryDihedralSubgroup] at h; omega

/-- Every dihedral subgroup $D_n \le \mathrm{SO}(3)$ lies in `Matrix.so3TorusNormalizer`. -/
theorem so3DihedralSubgroup_le_so3TorusNormalizer (n : ℕ) [NeZero n] :
    so3DihedralSubgroup n ≤ so3TorusNormalizer :=
  Subgroup.map_mono (binaryDihedralSubgroup_le_pin2Subgroup n)

/-- At $n = 1$, $D_1 \le \mathrm{SO}(3)$ (order $2$) is conjugate to
$C_2 \le T_{\mathrm{SO}(3)}$. -/
theorem so3DihedralSubgroup_one_conj_so3CyclicSubgroup_two :
    ∃ R : specialOrthogonalGroup (Fin 3) ℝ,
      (so3DihedralSubgroup 1).map (MulAut.conj R).toMonoidHom = so3CyclicSubgroup 2 := by
  obtain ⟨g, hg⟩ := binaryDihedralSubgroup_one_conj_su2CyclicSubgroup_four
  have h4 : su2CyclicSubgroup 4 = su2CyclicSubgroup (2 * 2) := by
    ext x; simp [mem_su2CyclicSubgroup_iff]
  refine ⟨toSO3 g, ?_⟩
  rw [so3DihedralSubgroup_def, Subgroup.map_map, show ((MulAut.conj (toSO3 g)).toMonoidHom.comp
      toSO3 : SU2 →* specialOrthogonalGroup (Fin 3) ℝ) =
      toSO3.comp (MulAut.conj g).toMonoidHom by ext x; simp,
    ← Subgroup.map_map, hg, h4, ← so3CyclicSubgroup_def]

/-- For $n \ge 3$, the normalizer of $D_n$ in $\mathrm{SO}(3)$ equals $D_{2n}$. -/
theorem normalizer_so3DihedralSubgroup (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Subgroup.normalizer (so3DihedralSubgroup n : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      so3DihedralSubgroup (2 * n) := by
  rw [so3DihedralSubgroup_def, normalizer_map_toSO3 (torusHom_neg_one_mem_binaryDihedralSubgroup n),
    normalizer_binaryDihedralSubgroup n hn, so3DihedralSubgroup_def]

/-- For $n \ge 3$, the Weyl group $W_{\mathrm{SO}(3)}(D_n)$ has cardinality $2$. -/
theorem natCard_so3DihedralSubgroup_normalizerQuotient (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Nat.card (so3DihedralSubgroup n).normalizerQuotient = 2 := by
  rw [so3DihedralSubgroup_def, Nat.card_congr
      (normalizerQuotientMapToSO3Equiv (torusHom_neg_one_mem_binaryDihedralSubgroup n)).toEquiv,
    natCard_binaryDihedralSubgroup_normalizerQuotient n hn]

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SO}(3)}(D_n) \simeq^* C_2$ for $n \ge 3$. -/
noncomputable def so3DihedralNormalizerQuotientEquiv (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (so3DihedralSubgroup n).normalizerQuotient ≃* Multiplicative (ZMod 2) :=
  (normalizerQuotientMapToSO3Equiv (torusHom_neg_one_mem_binaryDihedralSubgroup n)).trans
    (binaryDihedralNormalizerQuotientEquiv n hn)

end SO3TorusCyclicDihedral

section SO3Polyhedral

/-- The tetrahedral subgroup $A_4 \le \mathrm{SO}(3)$ of order $12$. -/
noncomputable def tetrahedralSO3 : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  binaryTetrahedralSU2.map toSO3

/-- Unfolding characterization of `Matrix.tetrahedralSO3`. -/
theorem tetrahedralSO3_def : tetrahedralSO3 = binaryTetrahedralSU2.map toSO3 := by rfl

/-- Membership criterion for `Matrix.tetrahedralSO3`. -/
theorem mem_tetrahedralSO3_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ tetrahedralSO3 ↔ ∃ g ∈ binaryTetrahedralSU2, toSO3 g = R := Subgroup.mem_map

/-- `Matrix.tetrahedralSO3` is finite. -/
instance instFiniteTetrahedralSO3 : Finite tetrahedralSO3 := finite_map_toSO3

/-- `Matrix.tetrahedralSO3` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_tetrahedralSO3 :
    IsClosed (tetrahedralSO3 : Set (specialOrthogonalGroup (Fin 3) ℝ)) := isClosed_of_finite_so3

/-- Exact cardinality $|A_4| = 12$ in $\mathrm{SO}(3)$. -/
theorem natCard_tetrahedralSO3 : Nat.card tetrahedralSO3 = 12 := by
  have h := natCard_map_toSO3 torusHom_neg_one_mem_binaryTetrahedralSU2
  rw [← tetrahedralSO3_def, natCard_binaryTetrahedralSU2] at h; omega

/-- The Klein four-group $D_2 \le \mathrm{SO}(3)$ lies in `Matrix.tetrahedralSO3`. -/
theorem so3DihedralSubgroup_two_le_tetrahedralSO3 : so3DihedralSubgroup 2 ≤ tetrahedralSO3 :=
  Subgroup.map_mono binaryDihedralSubgroup_two_le_binaryTetrahedralSU2

/-- The octahedral subgroup $\Sigma_4 \le \mathrm{SO}(3)$ of order $24$. -/
noncomputable def octahedralSO3 : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  binaryOctahedralSU2.map toSO3

/-- Unfolding characterization of `Matrix.octahedralSO3`. -/
theorem octahedralSO3_def : octahedralSO3 = binaryOctahedralSU2.map toSO3 := by rfl

/-- Membership criterion for `Matrix.octahedralSO3`. -/
theorem mem_octahedralSO3_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ octahedralSO3 ↔ ∃ g ∈ binaryOctahedralSU2, toSO3 g = R := Subgroup.mem_map

/-- `Matrix.octahedralSO3` is finite. -/
instance instFiniteOctahedralSO3 : Finite octahedralSO3 := finite_map_toSO3

/-- `Matrix.octahedralSO3` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_octahedralSO3 :
    IsClosed (octahedralSO3 : Set (specialOrthogonalGroup (Fin 3) ℝ)) := isClosed_of_finite_so3

/-- Exact cardinality $|\Sigma_4| = 24$ in $\mathrm{SO}(3)$. -/
theorem natCard_octahedralSO3 : Nat.card octahedralSO3 = 24 := by
  have h := natCard_map_toSO3 torusHom_neg_one_mem_binaryOctahedralSU2
  rw [← octahedralSO3_def, natCard_binaryOctahedralSU2] at h; omega

/-- `Matrix.tetrahedralSO3` is a subgroup of `Matrix.octahedralSO3`. -/
theorem tetrahedralSO3_le_octahedralSO3 : tetrahedralSO3 ≤ octahedralSO3 :=
  Subgroup.map_mono binaryTetrahedralSU2_le_binaryOctahedralSU2

/-- The icosahedral subgroup $A_5 \le \mathrm{SO}(3)$ of order $60$. -/
noncomputable def icosahedralSO3 : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  binaryIcosahedralSU2.map toSO3

/-- Unfolding characterization of `Matrix.icosahedralSO3`. -/
theorem icosahedralSO3_def : icosahedralSO3 = binaryIcosahedralSU2.map toSO3 := by rfl

/-- Membership criterion for `Matrix.icosahedralSO3`. -/
theorem mem_icosahedralSO3_iff {R : specialOrthogonalGroup (Fin 3) ℝ} :
    R ∈ icosahedralSO3 ↔ ∃ g ∈ binaryIcosahedralSU2, toSO3 g = R := Subgroup.mem_map

/-- `Matrix.icosahedralSO3` is finite. -/
instance instFiniteIcosahedralSO3 : Finite icosahedralSO3 := finite_map_toSO3

/-- `Matrix.icosahedralSO3` is closed in $\mathrm{SO}(3)$. -/
theorem isClosed_icosahedralSO3 :
    IsClosed (icosahedralSO3 : Set (specialOrthogonalGroup (Fin 3) ℝ)) := isClosed_of_finite_so3

/-- Exact cardinality $|A_5| = 60$ in $\mathrm{SO}(3)$. -/
theorem natCard_icosahedralSO3 : Nat.card icosahedralSO3 = 60 := by
  have h := natCard_map_toSO3 torusHom_neg_one_mem_binaryIcosahedralSU2
  rw [← icosahedralSO3_def, natCard_binaryIcosahedralSU2] at h; omega

/-- `Matrix.tetrahedralSO3` is a subgroup of `Matrix.icosahedralSO3`. -/
theorem tetrahedralSO3_le_icosahedralSO3 : tetrahedralSO3 ≤ icosahedralSO3 :=
  Subgroup.map_mono binaryTetrahedralSU2_le_binaryIcosahedralSU2

/-- The normalizer of $A_4$ in $\mathrm{SO}(3)$ equals $\Sigma_4$. -/
theorem normalizer_tetrahedralSO3 :
    Subgroup.normalizer (tetrahedralSO3 : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      octahedralSO3 := by
  rw [tetrahedralSO3_def, normalizer_map_toSO3 torusHom_neg_one_mem_binaryTetrahedralSU2,
    normalizer_binaryTetrahedralSU2, octahedralSO3_def]

/-- The Weyl group $W_{\mathrm{SO}(3)}(A_4)$ has cardinality $2$. -/
theorem natCard_tetrahedralSO3_normalizerQuotient :
    Nat.card tetrahedralSO3.normalizerQuotient = 2 := by
  rw [tetrahedralSO3_def, Nat.card_congr
      (normalizerQuotientMapToSO3Equiv torusHom_neg_one_mem_binaryTetrahedralSU2).toEquiv,
    natCard_binaryTetrahedralSU2_normalizerQuotient]

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SO}(3)}(A_4) \simeq^* C_2$. -/
noncomputable def tetrahedralNormalizerQuotientEquiv :
    tetrahedralSO3.normalizerQuotient ≃* Multiplicative (ZMod 2) :=
  (normalizerQuotientMapToSO3Equiv torusHom_neg_one_mem_binaryTetrahedralSU2).trans
    binaryTetrahedralNormalizerQuotientEquiv

/-- The normalizer of the Klein four-group $D_2$ in $\mathrm{SO}(3)$ equals $\Sigma_4$. -/
theorem normalizer_so3DihedralSubgroup_two :
    Subgroup.normalizer (so3DihedralSubgroup 2 : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      octahedralSO3 := by
  rw [so3DihedralSubgroup_def, normalizer_map_toSO3 (torusHom_neg_one_mem_binaryDihedralSubgroup 2),
    normalizer_binaryDihedralSubgroup_two, octahedralSO3_def]

/-- The Weyl group $W_{\mathrm{SO}(3)}(D_2)$ has cardinality $6$. -/
theorem natCard_so3DihedralSubgroup_two_normalizerQuotient :
    Nat.card (so3DihedralSubgroup 2).normalizerQuotient = 6 := by
  rw [so3DihedralSubgroup_def, Nat.card_congr
      (normalizerQuotientMapToSO3Equiv (torusHom_neg_one_mem_binaryDihedralSubgroup 2)).toEquiv,
    natCard_binaryDihedralSubgroup_two_normalizerQuotient]

/-- Canonical Weyl-group isomorphism $W_{\mathrm{SO}(3)}(D_2) \simeq^* D_3$ (order $6$). -/
noncomputable def so3DihedralTwoNormalizerQuotientEquiv :
    (so3DihedralSubgroup 2).normalizerQuotient ≃* DihedralGroup 3 :=
  (normalizerQuotientMapToSO3Equiv (torusHom_neg_one_mem_binaryDihedralSubgroup 2)).trans
    binaryDihedralTwoNormalizerQuotientEquiv

/-- The octahedral subgroup $\Sigma_4$ is self-normalizing in $\mathrm{SO}(3)$. -/
theorem normalizer_octahedralSO3 :
    Subgroup.normalizer (octahedralSO3 : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      octahedralSO3 := by
  rw [octahedralSO3_def, normalizer_map_toSO3 torusHom_neg_one_mem_binaryOctahedralSU2,
    normalizer_binaryOctahedralSU2]

/-- The Weyl group $W_{\mathrm{SO}(3)}(\Sigma_4)$ is trivial. -/
theorem subsingleton_octahedralSO3_normalizerQuotient :
    Subsingleton octahedralSO3.normalizerQuotient :=
  subsingleton_normalizerQuotient_of_eq normalizer_octahedralSO3

/-- The icosahedral subgroup $A_5$ is self-normalizing in $\mathrm{SO}(3)$. -/
theorem normalizer_icosahedralSO3 :
    Subgroup.normalizer (icosahedralSO3 : Set (specialOrthogonalGroup (Fin 3) ℝ)) =
      icosahedralSO3 := by
  rw [icosahedralSO3_def, normalizer_map_toSO3 torusHom_neg_one_mem_binaryIcosahedralSU2,
    normalizer_binaryIcosahedralSU2]

/-- The Weyl group $W_{\mathrm{SO}(3)}(A_5)$ is trivial. -/
theorem subsingleton_icosahedralSO3_normalizerQuotient :
    Subsingleton icosahedralSO3.normalizerQuotient :=
  subsingleton_normalizerQuotient_of_eq normalizer_icosahedralSO3

/-- **The icosahedral subgroup `Matrix.icosahedralSO3` ($A_5$) is perfect**: its abelianization
is trivial. -/
theorem subsingleton_abelianization_icosahedralSO3 :
    Subsingleton (Group.Abelianization icosahedralSO3) := by
  have : Subsingleton (Group.Abelianization binaryIcosahedralSU2) :=
    subsingleton_abelianization_binaryIcosahedralSU2
  let ψ : binaryIcosahedralSU2 →* icosahedralSO3 :=
    (toSO3.comp binaryIcosahedralSU2.subtype).codRestrict icosahedralSO3 fun g ↦ ⟨g.1, g.2, rfl⟩
  have hsurj : Function.Surjective ψ := fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩
  exact Function.Surjective.subsingleton (f := Group.Abelianization.map ψ) fun w ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective w; obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Group.Abelianization.of x, rfl⟩

end SO3Polyhedral

end Matrix
