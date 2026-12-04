module

public import PaperLib.NumberTheory.LSeries.SubringZeta.Irreducible

import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Liu's Mod-$p$ Ideal, Cotangent Fullness, and Thickened Subring $\mathbb{Z}\cdot 1 + p S$

This module develops the cotangent fullness condition in Liu's ideal-quotient theory on irreducible
subrings of $\mathbb{Z}^n = (\mathrm{Fin}\ n \to \mathbb{Z})$ and proves that every thickened
subring $\mathbb{Z} \cdot \mathbf{1} + p S$ is both irreducible and full at $p$:

1. **Mod-$p$ ideal and fullness (`Subring.pIdeal`, `Subring.pMultipleSubgroup`,
   `Subring.IsFullAt`)**: the ideal $\mathfrak{m}_L = L \cap p\mathbb{Z}^n$ of elements of $L$
   with all coordinates divisible by $p$, its additive subgroup in $\mathbb{Z}^n$, and Liu's
   cotangent fullness predicate $\#(\mathfrak{m}_L / (\mathfrak{m}_L^2 + p L)) = p^{n - 1}$.
2. **Thickening $\mathbb{Z}\cdot \mathbf{1} + p S$ (`Subring.oneAddSMul`)**: for $0 < p$ and any
   finite-index subring $S \le \mathbb{Z}^{n+1}$, $\mathbb{Z}\cdot \mathbf{1} + p S$ has relative
   index $p^n$ in $S$, is irreducible at $p$, and satisfies `Subring.IsFullAt p`.

## Main declarations

* `Subring.pIdeal`, `Subring.pIdeal_def`, `Subring.mem_pIdeal`,
  `Subring.pMultipleSubgroup`, `Subring.pMultipleSubgroup_def`,
  `Subring.mem_pMultipleSubgroup`, `Subring.pMultipleSubgroup_le`.
* `Subring.IsFullAt`, `Subring.isFullAt_def`, `Subring.isFullAt_iff`.
* `Subring.pSMul_relIndex_in_subring`.
* `Subring.oneAddSMul`, `Subring.oneAddSMul_def`, `Subring.mem_oneAddSMul`,
  `Subring.oneAddSMul_eq_closure`, `Subring.oneAddSMul_le`, `Subring.oneAddSMul_isIrreducible`,
  `Subring.closure_one_smul_isIrreducible`, `Subring.mem_pMultipleSubgroup_oneAddSMul`,
  `Subring.relIndex_oneAddSMul`, `Subring.index_oneAddSMul`, `Subring.oneAddSMul_isFullAt`,
  `Subring.closure_one_smul_isFullAt`.
-/

@[expose] public section

open scoped Matrix

namespace Subring

section PIdealAndFullness

/-- The ideal `pIdeal p L` of a unital subring `L : Subring (Fin n → ℤ)` consisting of all
elements of `L` whose coordinates are all divisible by `p`. -/
def pIdeal {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) : Ideal L where
  carrier := {x : L | ∀ i : Fin n, (p : ℤ) ∣ (x : Fin n → ℤ) i}
  zero_mem' _ := dvd_zero _
  add_mem' hx hy i := dvd_add (hx i) (hy i)
  smul_mem' _ _ hx i := dvd_mul_of_dvd_right (hx i) _

/-- Definitional unfolding of `Subring.pIdeal`. -/
theorem pIdeal_def {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) :
    L.pIdeal p =
      { carrier := {x : L | ∀ i : Fin n, (p : ℤ) ∣ (x : Fin n → ℤ) i}
        zero_mem' := fun _ ↦ dvd_zero _
        add_mem' := fun hx hy i ↦ dvd_add (hx i) (hy i)
        smul_mem' := fun _ _ hx i ↦ dvd_mul_of_dvd_right (hx i) _ } :=
  rfl

/-- Membership characterization for `Subring.pIdeal`. -/
@[simp, grind =]
theorem mem_pIdeal {n p : ℕ} {L : Subring (Fin n → ℤ)} {x : L} :
    x ∈ L.pIdeal p ↔ ∀ i : Fin n, (p : ℤ) ∣ (x : Fin n → ℤ) i :=
  Iff.rfl

/-- The underlying additive subgroup of `L.pIdeal p` inside `Fin n → ℤ`. -/
def pMultipleSubgroup {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) :=
  (L.pIdeal p).toAddSubgroup.map L.subtype.toAddMonoidHom

/-- Definitional unfolding of `Subring.pMultipleSubgroup`. -/
theorem pMultipleSubgroup_def {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) :
    L.pMultipleSubgroup p = (L.pIdeal p).toAddSubgroup.map L.subtype.toAddMonoidHom :=
  rfl

/-- Membership characterization for `Subring.pMultipleSubgroup`. -/
@[simp, grind =]
theorem mem_pMultipleSubgroup {n p : ℕ} {L : Subring (Fin n → ℤ)} {x : Fin n → ℤ} :
    x ∈ L.pMultipleSubgroup p ↔ x ∈ L ∧ ∀ i : Fin n, (p : ℤ) ∣ x i := by
  simp only [pMultipleSubgroup, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, mem_pIdeal,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Subring.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right, exists_prop]

/-- `Subring.pMultipleSubgroup p L` is contained in `L.toAddSubgroup`. -/
theorem pMultipleSubgroup_le {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) :
    L.pMultipleSubgroup p ≤ L.toAddSubgroup := fun _ hx ↦ (mem_pMultipleSubgroup.mp hx).1

/-- A subring `L : Subring (Fin n → ℤ)` is *full* at `p` if it is irreducible at `p` and the
cotangent quotient `m / (m ^ 2 + p • L)` (for `m = L.pIdeal p`) has cardinality `p ^ (n - 1)`. -/
def IsFullAt {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) : Prop :=
  L.IsIrreducible p ∧
    Nat.card (L.pIdeal p ⧸
      Submodule.comap (L.pIdeal p).subtype (L.pIdeal p ^ 2 + Ideal.span {(p : L)})) = p ^ (n - 1)

/-- Definitional unfolding of `Subring.IsFullAt`. -/
theorem isFullAt_def {n : ℕ} (p : ℕ) (L : Subring (Fin n → ℤ)) :
    L.IsFullAt p = (L.IsIrreducible p ∧
      Nat.card (L.pIdeal p ⧸
        Submodule.comap (L.pIdeal p).subtype (L.pIdeal p ^ 2 + Ideal.span {(p : L)})) =
          p ^ (n - 1)) :=
  rfl

/-- Characterization of `Subring.IsFullAt`. -/
@[simp, grind =]
theorem isFullAt_iff {n p : ℕ} {L : Subring (Fin n → ℤ)} :
    L.IsFullAt p ↔ L.IsIrreducible p ∧
      Nat.card (L.pIdeal p ⧸
        Submodule.comap (L.pIdeal p).subtype (L.pIdeal p ^ 2 + Ideal.span {(p : L)})) =
          p ^ (n - 1) :=
  Iff.rfl

/-- The thickened unital subring `ℤ • 1 + (p : ℤ) • S` inside `Fin n → ℤ`. -/
def oneAddSMul {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) : Subring (Fin n → ℤ) where
  carrier := {x : Fin n → ℤ | ∃ m : ℤ, ∃ s ∈ S, x = m • (1 : Fin n → ℤ) + (p : ℤ) • s}
  zero_mem' := ⟨0, 0, S.zero_mem, by simp⟩
  one_mem' := ⟨1, 0, S.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m₁, s₁, hs₁, rfl⟩ ⟨m₂, s₂, hs₂, rfl⟩
    refine ⟨m₁ + m₂, s₁ + s₂, S.add_mem hs₁ hs₂, funext fun i ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring
  neg_mem' := by
    rintro _ ⟨m, s, hs, rfl⟩
    refine ⟨-m, -s, S.neg_mem hs, funext fun i ↦ ?_⟩
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring
  mul_mem' := by
    rintro _ _ ⟨m₁, s₁, hs₁, rfl⟩ ⟨m₂, s₂, hs₂, rfl⟩
    refine ⟨m₁ * m₂, m₁ • s₂ + m₂ • s₁ + (p : ℤ) • (s₁ * s₂),
      S.add_mem (S.add_mem (S.zsmul_mem hs₂ m₁) (S.zsmul_mem hs₁ m₂))
        (S.zsmul_mem (S.mul_mem hs₁ hs₂) (p : ℤ)), funext fun i ↦ ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring

/-- Definitional unfolding of `Subring.oneAddSMul`. -/
theorem oneAddSMul_def {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    (oneAddSMul p S : Set (Fin n → ℤ)) =
      {x : Fin n → ℤ | ∃ m : ℤ, ∃ s ∈ S, x = m • (1 : Fin n → ℤ) + (p : ℤ) • s} :=
  rfl

/-- Membership characterization for `Subring.oneAddSMul`. -/
@[simp, grind =]
theorem mem_oneAddSMul {n p : ℕ} {S : Subring (Fin n → ℤ)} {x : Fin n → ℤ} :
    x ∈ oneAddSMul p S ↔ ∃ m : ℤ, ∃ s ∈ S, x = m • (1 : Fin n → ℤ) + (p : ℤ) • s :=
  Iff.rfl

/-- `Subring.oneAddSMul p S` equals `Subring.closure (insert 1 ((p : ℤ) • S))`. -/
theorem oneAddSMul_eq_closure {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    oneAddSMul p S = Subring.closure
      (insert (1 : Fin n → ℤ) ((fun s ↦ (p : ℤ) • s) '' (S : Set (Fin n → ℤ)))) := by
  apply le_antisymm
  · rintro x ⟨m, s, hs, rfl⟩
    exact Subring.add_mem _ (Subring.zsmul_mem _ (Subring.subset_closure (Set.mem_insert _ _)) m)
      (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩))
  · rw [Subring.closure_le]
    rintro x (rfl | ⟨s, hs, rfl⟩)
    · exact (oneAddSMul p S).one_mem
    · exact mem_oneAddSMul.mpr ⟨0, s, hs, by simp⟩

/-- `Subring.oneAddSMul p S` is contained in `S`. -/
theorem oneAddSMul_le {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) : oneAddSMul p S ≤ S := by
  rintro x ⟨m, s, hs, rfl⟩
  exact S.add_mem (S.zsmul_mem S.one_mem m) (S.zsmul_mem hs (p : ℤ))

/-- `Subring.oneAddSMul p S` is always irreducible at `p`. -/
theorem oneAddSMul_isIrreducible {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    (oneAddSMul p S).IsIrreducible p := by
  rw [Subring.isIrreducible_iff]
  rintro x ⟨m, s, _, rfl⟩ i j
  simp

/-- `Subring.closure (insert 1 ((p : ℤ) • S))` is always irreducible at `p`. -/
theorem closure_one_smul_isIrreducible {n : ℕ} (p : ℕ) (S : Subring (Fin n → ℤ)) :
    (Subring.closure
      (insert (1 : Fin n → ℤ) ((fun s ↦ (p : ℤ) • s) '' (S : Set (Fin n → ℤ))))).IsIrreducible p :=
  oneAddSMul_eq_closure p S ▸ oneAddSMul_isIrreducible p S

/-- In dimension `n + 1`, `pMultipleSubgroup p (oneAddSMul p S)` is the image `(p : ℤ) • S`. -/
theorem mem_pMultipleSubgroup_oneAddSMul {n p : ℕ} {S : Subring (Fin (n + 1) → ℤ)}
    {x : Fin (n + 1) → ℤ} :
    x ∈ (oneAddSMul p S).pMultipleSubgroup p ↔ ∃ s ∈ S, x = (p : ℤ) • s := by
  rw [mem_pMultipleSubgroup, mem_oneAddSMul]
  constructor
  · rintro ⟨⟨m, s, hs, rfl⟩, hdvd⟩
    have hm_dvd : (p : ℤ) ∣ m := by
      have h0 := hdvd 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h0
      exact (dvd_add_left (dvd_mul_right _ _)).mp h0
    rcases hm_dvd with ⟨k, rfl⟩
    refine ⟨k • (1 : Fin (n + 1) → ℤ) + s, S.add_mem (S.zsmul_mem S.one_mem k) hs,
      funext fun i ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]; ring
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨0, s, hs, by simp⟩, fun i ↦ dvd_mul_right _ _⟩

/-- For `0 < p` and any finite-index subring `S : Subring (Fin m → ℤ)`, the subgroup `(p : ℤ) • S`
has relative index `p ^ m` inside `S`. -/
theorem pSMul_relIndex_in_subring {m p : ℕ} (hp : 0 < p) (S : Subring (Fin m → ℤ))
    (hS : S.toAddSubgroup.FiniteIndex) :
    (S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))).relIndex S.toAddSubgroup = p ^ m := by
  let A := S.toAddSubgroup.hermiteNormalForm hS
  have hHNF := S.toAddSubgroup.hermiteNormalForm_isColHermiteNormalForm hS
  have hlat := S.toAddSubgroup.intLatticeSubgroup_hermiteNormalForm hS
  have hinjA : Function.Injective A.mulVecLin :=
    Matrix.mulVec_injective_of_det_ne_zero hHNF.det_ne_zero
  let eFun : (Fin m → ℤ) →+ S.toAddSubgroup :=
    (A.mulVecLin.toAddMonoidHom).codRestrict S.toAddSubgroup fun x ↦ by
      rw [← hlat]
      exact Matrix.mem_intLatticeSubgroup_iff.mpr ⟨x, rfl⟩
  have heBij : Function.Bijective eFun :=
    ⟨fun x y hxy ↦ hinjA (congrArg Subtype.val hxy), fun ⟨v, hv⟩ ↦ by
      obtain ⟨x, hx⟩ := Matrix.mem_intLatticeSubgroup_iff.mp (hlat.symm ▸ hv)
      exact ⟨x, Subtype.ext hx⟩⟩
  let e : (Fin m → ℤ) ≃+ S.toAddSubgroup := AddEquiv.ofBijective eFun heBij
  let pS := S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))
  let K : AddSubgroup (Fin m → ℤ) := pS.comap (S.toAddSubgroup.subtype.comp e.toAddMonoidHom)
  have hK_eq : K = (NumberTheory.modRingHom m p).toAddMonoidHom.ker := by
    ext x
    rw [AddSubgroup.mem_comap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddSubgroup.coe_subtype, NumberTheory.mem_ker_modRingHom_iff]
    have hex : (e x : Fin m → ℤ) = A *ᵥ x := rfl
    rw [hex]
    constructor
    · rintro ⟨s, hs, hxs⟩
      have hs_lat : s ∈ Matrix.intLatticeSubgroup A := by rwa [hlat]
      obtain ⟨y, rfl⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hs_lat
      have hxs' : A *ᵥ ((p : ℤ) • y) = A *ᵥ x := by rw [Matrix.mulVec_smul]; exact hxs
      have hxy : x = (p : ℤ) • y := (hinjA hxs').symm
      intro i; rw [hxy]; exact dvd_mul_right _ _
    · intro hx
      let y : Fin m → ℤ := fun i ↦ x i / (p : ℤ)
      have hxy : x = (p : ℤ) • y := funext fun i ↦ (Int.mul_ediv_cancel' (hx i)).symm
      refine ⟨A *ᵥ y, ?_, ?_⟩
      · rw [← hlat]; exact Matrix.mem_intLatticeSubgroup_iff.mpr ⟨y, rfl⟩
      · change (p : ℤ) • (A *ᵥ y) = A *ᵥ x
        rw [← Matrix.mulVec_smul, ← hxy]
  let qHom : (Fin m → ℤ) →+ S.toAddSubgroup ⧸ pS.addSubgroupOf S.toAddSubgroup :=
    (QuotientAddGroup.mk' (pS.addSubgroupOf S.toAddSubgroup)).comp e.toAddMonoidHom
  have hq_surj : Function.Surjective qHom :=
    (QuotientAddGroup.mk'_surjective _).comp e.surjective
  have hq_ker : qHom.ker = K := by
    ext x
    simp only [qHom, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.coe_mk',
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, K, AddSubgroup.mem_comap,
      AddEquiv.coe_toAddMonoidHom, AddSubgroup.coe_subtype]
  have hcard : Nat.card (S.toAddSubgroup ⧸ pS.addSubgroupOf S.toAddSubgroup) =
      Nat.card ((Fin m → ℤ) ⧸ K) := by
    rw [← hq_ker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qHom hq_surj).symm.toEquiv
  change Nat.card (S.toAddSubgroup ⧸ pS.addSubgroupOf S.toAddSubgroup) = p ^ m
  rw [hcard, hK_eq, ← AddSubgroup.index_eq_card, NumberTheory.index_ker_modRingHom m hp]

private lemma card_quotient_pIdeal_oneAddSMul {n p : ℕ} (hp : 0 < p)
    (S : Subring (Fin (n + 1) → ℤ)) :
    Nat.card ((oneAddSMul p S).pIdeal p ⧸
      Submodule.comap ((oneAddSMul p S).pIdeal p).subtype
        ((oneAddSMul p S).pIdeal p ^ 2 + Ideal.span {(p : oneAddSMul p S)})) =
      (oneAddSMul p S).toAddSubgroup.relIndex S.toAddSubgroup := by
  let T := oneAddSMul p S
  let m := T.pIdeal p
  let J : Ideal T := m ^ 2 + Ideal.span {(p : T)}
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hsq_le : m ^ 2 ≤ Ideal.span {(p : T)} := by
    rw [pow_two, Ideal.mul_le]
    rintro ⟨a, ha⟩ ha' ⟨b, hb⟩ hb'
    rw [mem_pIdeal] at ha' hb'
    obtain ⟨sa, hsa, ha_eq⟩ := mem_pMultipleSubgroup_oneAddSMul.mp
      (mem_pMultipleSubgroup.mpr ⟨ha, ha'⟩)
    obtain ⟨sb, hsb, hb_eq⟩ := mem_pMultipleSubgroup_oneAddSMul.mp
      (mem_pMultipleSubgroup.mpr ⟨hb, hb'⟩)
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨(p : ℤ) • (sa * sb), mem_oneAddSMul.mpr ⟨0, sa * sb, S.mul_mem hsa hsb,
      by simp⟩⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    have hai := congrFun ha_eq i
    have hbi := congrFun hb_eq i
    simp only [Subring.coe_mul, Pi.mul_apply]
    have hpT : ((p : T) : Fin (n + 1) → ℤ) i = (p : ℤ) := rfl
    rw [hpT, hai, hbi]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring
  have hJ_eq : J = Ideal.span {(p : T)} := sup_of_le_right hsq_le
  let φ : S.toAddSubgroup →+ (m ⧸ Submodule.comap m.subtype J) :=
    { toFun := fun s ↦ Submodule.Quotient.mk ⟨⟨(p : ℤ) • s.1,
        mem_oneAddSMul.mpr ⟨0, s.1, s.2, by simp⟩⟩, mem_pIdeal.mpr fun i ↦ dvd_mul_right _ _⟩
      map_zero' := by
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        rw [Submodule.mem_comap]
        convert J.zero_mem
        ext i; simp
      map_add' := fun s₁ s₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext (funext fun i ↦ ?_)))
        change (p : ℤ) * (s₁.1 i + s₂.1 i) = (p : ℤ) * s₁.1 i + (p : ℤ) * s₂.1 i
        ring }
  have hsurj : Function.Surjective φ := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨s, hs, hxs⟩ := mem_pMultipleSubgroup_oneAddSMul.mp
        (mem_pMultipleSubgroup.mpr ⟨x.1.2, (mem_pIdeal.mp x.2)⟩)
      exact ⟨⟨s, hs⟩, congrArg Submodule.Quotient.mk
        (Subtype.ext (Subtype.ext (funext fun i ↦ (congrFun hxs i).symm)))⟩
  have hker : φ.ker = T.toAddSubgroup.addSubgroupOf S.toAddSubgroup := by
    ext ⟨s, hs⟩
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change (Submodule.Quotient.mk ⟨⟨(p : ℤ) • s, mem_oneAddSMul.mpr ⟨0, s, hs, by simp⟩⟩,
        mem_pIdeal.mpr fun i ↦ dvd_mul_right _ _⟩ : m ⧸ Submodule.comap m.subtype J) =
      0 ↔ s ∈ T.toAddSubgroup
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hJ_eq, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨⟨t, ht⟩, hmul⟩
      have hvec := congrArg (fun u : T ↦ (u : Fin (n + 1) → ℤ)) hmul
      have hst : s = t := funext fun i ↦ mul_left_cancel₀ hpZ (by
        have hi := congrFun hvec i
        change (p : ℤ) * s i = (p : ℤ) * t i at hi
        exact hi)
      exact hst ▸ ht
    · intro hsT
      refine ⟨⟨s, hsT⟩, Subtype.ext (funext fun i ↦ ?_)⟩
      change (p : ℤ) * s i = (p : ℤ) * s i
      rfl
  have heq := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  rw [← Nat.card_congr heq.toEquiv, hker]
  rfl

/-- Relative index of `oneAddSMul p S` inside `S` equals `p ^ n` for `S ≤ Fin (n + 1) → ℤ`. -/
theorem relIndex_oneAddSMul {n p : ℕ} (hp : 0 < p) (S : Subring (Fin (n + 1) → ℤ))
    (hS : S.toAddSubgroup.FiniteIndex) :
    (oneAddSMul p S).toAddSubgroup.relIndex S.toAddSubgroup = p ^ n := by
  let pS := S.toAddSubgroup.map (zsmulAddGroupHom (p : ℤ))
  let T := (oneAddSMul p S).toAddSubgroup
  have hpS_T : pS ≤ T := fun _ ⟨s, hs, h⟩ ↦ h ▸ mem_oneAddSMul.mpr ⟨0, s, hs, by simp⟩
  have htower := AddSubgroup.relIndex_mul_relIndex pS T S.toAddSubgroup hpS_T (oneAddSMul_le p S)
  have hpS_S : pS.relIndex S.toAddSubgroup = p ^ (n + 1) := pSMul_relIndex_in_subring hp S hS
  have hpS_T_idx : pS.relIndex T = p := by
    let ψ : ℤ →+ T ⧸ pS.addSubgroupOf T :=
      { toFun := fun m ↦ QuotientAddGroup.mk ⟨m • (1 : Fin (n + 1) → ℤ),
          mem_oneAddSMul.mpr ⟨m, 0, S.zero_mem, by simp⟩⟩
        map_zero' := by simp [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        map_add' := fun a b ↦ by
          rw [← QuotientAddGroup.mk_add]; congr 1; ext i; simp }
    have hψ_surj : Function.Surjective ψ := fun q ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        rcases mem_oneAddSMul.mp x.2 with ⟨m, s, hs, hxm⟩
        refine ⟨m, ?_⟩
        symm
        change QuotientAddGroup.mk x = QuotientAddGroup.mk ⟨m • (1 : Fin (n + 1) → ℤ), _⟩
        rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
        refine ⟨-s, S.neg_mem hs, funext fun i ↦ ?_⟩
        have hi := congrFun hxm i
        simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul, Pi.one_apply, zsmulAddGroupHom_apply] at hi ⊢
        rw [hi]; ring
    have hψ_ker : ψ.ker = AddSubgroup.zmultiples (p : ℤ) := by
      ext m
      rw [AddMonoidHom.mem_ker]
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, Int.mem_zmultiples_iff]
      constructor
      · rintro ⟨s, _, hsm⟩
        have h0 := congrFun hsm 0
        simp only [zsmulAddGroupHom_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at h0
        exact ⟨s 0, h0.symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k • (1 : Fin (n + 1) → ℤ), S.zsmul_mem S.one_mem k,
          funext fun i ↦ by simp [mul_comm]⟩
    have heq := QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
    change Nat.card (T ⧸ pS.addSubgroupOf T) = p
    rw [Nat.card_congr heq.symm.toEquiv, hψ_ker, ← AddSubgroup.index_eq_card, Int.index_zmultiples,
      Int.natAbs_natCast]
  rw [hpS_T_idx, hpS_S, pow_succ'] at htower
  exact mul_left_cancel₀ hp.ne' htower

/-- Total index of `oneAddSMul p S` in `Fin (n + 1) → ℤ`. -/
theorem index_oneAddSMul {n p : ℕ} (hp : 0 < p) (S : Subring (Fin (n + 1) → ℤ))
    (hS : S.toAddSubgroup.FiniteIndex) :
    (oneAddSMul p S).toAddSubgroup.index = p ^ n * S.toAddSubgroup.index := by
  have h := AddSubgroup.relIndex_mul_index (H := (oneAddSMul p S).toAddSubgroup)
    (K := S.toAddSubgroup) (oneAddSMul_le p S)
  rw [relIndex_oneAddSMul hp S hS] at h
  exact h.symm

/-- For `0 < p` and any finite-index subring `S : Subring (Fin (n + 1) → ℤ)`, `oneAddSMul p S`
is full at `p`. -/
theorem oneAddSMul_isFullAt {n p : ℕ} (hp : 0 < p) (S : Subring (Fin (n + 1) → ℤ))
    (hS : S.toAddSubgroup.FiniteIndex) :
    (oneAddSMul p S).IsFullAt p := by
  refine ⟨oneAddSMul_isIrreducible p S, ?_⟩
  rw [card_quotient_pIdeal_oneAddSMul hp S, relIndex_oneAddSMul hp S hS, Nat.add_sub_cancel]

/-- For `0 < p` and any finite-index subring `S : Subring (Fin (n + 1) → ℤ)`,
`Subring.closure (insert 1 ((p : ℤ) • S))` is full at `p`. -/
theorem closure_one_smul_isFullAt {n p : ℕ} (hp : 0 < p) (S : Subring (Fin (n + 1) → ℤ))
    (hS : S.toAddSubgroup.FiniteIndex) :
    (Subring.closure
      (insert (1 : Fin (n + 1) → ℤ)
        ((fun s ↦ (p : ℤ) • s) '' (S : Set (Fin (n + 1) → ℤ))))).IsFullAt p :=
  oneAddSMul_eq_closure p S ▸ oneAddSMul_isFullAt hp S hS

end PIdealAndFullness

end Subring
