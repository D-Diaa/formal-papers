module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Algebra.MonoidAlgebra.Cyclic
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.RepresentationTheory.Augmentation.Basic

import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Modular Cyclic Augmentation Splitting, Prime-Power Norms, and Unipotent Jordan Filtration

This module develops modular representation theory for finite and cyclic groups when Maschke's
invertibility hypothesis fails:

1. **Augmentation splitting and non-triviality**: `TauCeti.permutationAugmentation R G G` admits a
   $G$-equivariant section iff $|G| \cdot 1_R \in R^\times$ (hence none when $\mathrm{char}(R) = p
   \mid |G|$), and $R[G]$ is never equivalent to a trivial representation for nontrivial $R, G$.
2. **Power-difference augmentation basis**: for finite cyclic $C = \langle \sigma \rangle$,
   $(\sigma - 1)^k \in \ker(\varepsilon)$ ($k \ge 1$), $x \in \ker(\varepsilon)$ iff its $0$-th
   coordinate in `TauCeti.MonoidAlgebra.basisSubOnePow` vanishes, $((\sigma - 1)^{i+1})_{i < |C|-1}$
   is a free $R$-basis of $\ker(\varepsilon)$, and $\ker(\varepsilon) = R[C](\sigma - 1)$.
3. **Characteristic-$p$ prime-power norm identity**: $(X - 1)^{p^r - 1} = \sum_{j < p^r} X^j$ in
   $R[X]$, yielding $(\rho(\sigma) - \mathrm{id}_V)^{p^r} = 0$,
   $(\rho(\sigma) - \mathrm{id}_V)^{p^r - 1} = N_\rho$, and exact nilpotency index $p^r$ on $R[C]$.
4. **Unipotent filtration and Jordan lattice of $K[C_{p^r}]$**: $K_k(\rho)$ and $I_k(\rho)$ form
   monotone/antitone subrepresentation chains; over a field $K$ of characteristic $p$ with
   $|C| = p^r$, $\dim_K K_d(\rho_{\mathrm{reg}}) = \min(d, p^r)$, $I_k(\rho_{\mathrm{reg}}) =
   K_{p^r - k}(\rho_{\mathrm{reg}})$, $W = K_{\dim_K W}(\rho_{\mathrm{reg}})$, and $W \mapsto
   \dim_K W$ is an order isomorphism onto $\mathrm{Fin}(p^r + 1)$, proving uniseriality, socle
   containment, indecomposability, and reducibility ($r \ge 1$), with $\mathbb{F}_p[C_p]$ witnesses.

## Main declarations

- `PaperLib.Rep.exists_section_permutationAugmentation_iff_isUnit_card`,
  `PaperLib.Rep.not_exists_section_permutationAugmentation_of_dvd_char`,
  `PaperLib.Rep.not_exists_section_permutationAugmentation_zmod_of_dvd_char`,
  `PaperLib.Representation.ofMulAction_self_not_equiv_trivial`.
- `PaperLib.MonoidAlgebra.of_sub_one_pow_mem_augmentationSubrepresentation`,
  `PaperLib.MonoidAlgebra.sumCoords_basisSubOnePow_repr`,
  `PaperLib.MonoidAlgebra.mem_augmentationSubrepresentation_iff_repr_zero`,
  `PaperLib.MonoidAlgebra.basisAugmentationSubOnePow`,
  `PaperLib.MonoidAlgebra.coe_basisAugmentationSubOnePow_apply`,
  `PaperLib.MonoidAlgebra.toSubmodule_augmentationSubrepresentation_eq_range_mulRight`,
  `PaperLib.MonoidAlgebra.toSubmodule_augmentationSubrepresentation_eq_ideal_span`.
- `PaperLib.Polynomial.X_sub_one_pow_prime_pow_sub_one`,
  `PaperLib.Representation.sub_id_pow_prime_pow_eq_zero`,
  `PaperLib.Representation.sub_id_pow_prime_pow_sub_one_eq_norm`,
  `PaperLib.Representation.ofMulAction_sub_id_pow_prime_pow_sub_one_ne_zero`,
  `PaperLib.Representation.ofMulAction_sub_id_pow_eq_zero_iff`.
- `PaperLib.Representation.apply_mem_ker_sub_id_pow`,
  `PaperLib.Representation.apply_mem_range_sub_id_pow`,
  `PaperLib.Representation.unipotentKerSubrep`,
  `PaperLib.Representation.unipotentRangeSubrep`.
- `PaperLib.Representation.finrank_subrepresentation_ofMulAction_le`,
  `PaperLib.Representation.finrank_unipotentKerSubrep_ofMulAction`,
  `PaperLib.Representation.unipotentRangeSubrep_eq_unipotentKerSubrep_ofMulAction`,
  `PaperLib.Representation.finrank_unipotentRangeSubrep_ofMulAction`,
  `PaperLib.Representation.eq_unipotentKerSubrep_finrank_ofMulAction`,
  `PaperLib.Representation.subrepresentationOfMulActionOrderIsoFin`,
  `PaperLib.Representation.subrepresentation_ofMulAction_le_or_le`,
  `PaperLib.Representation.subrepresentation_ofMulAction_ne_bot_iff_unipotentKerSubrep_one_le`,
  `PaperLib.Representation.subrepresentation_ofMulAction_inf_ne_bot`,
  `PaperLib.Representation.not_exists_isCompl_subrepresentation_ofMulAction`,
  `PaperLib.Representation.not_isIrreducible_ofMulAction_of_one_le`,
  `PaperLib.Representation.subrepresentationOfMulActionZModOrderIsoFin`,
  `PaperLib.Representation.not_isIrreducible_ofMulAction_zmod_prime`,
  `PaperLib.Representation.not_exists_isCompl_subrepresentation_ofMulAction_zmod_prime`.
-/

public section

open CategoryTheory
open scoped Polynomial

namespace PaperLib

namespace Rep

section AugmentationSection

universe u

variable {R G : Type u} [Ring R] [Group G] [Finite G]

/-- For a finite group $G$ and an arbitrary ring $R$, `TauCeti.permutationAugmentation R G G`
admits a $G$-equivariant right inverse if and only if $|G| \cdot 1_R$ is a unit in $R$. -/
theorem exists_section_permutationAugmentation_iff_isUnit_card :
    (∃ s : Rep.trivial R G R ⟶ Rep.ofMulAction R G G,
      s ≫ TauCeti.permutationAugmentation R G G = 𝟙 _) ↔ IsUnit (Nat.card G : R) := by
  let _ := Fintype.ofFinite G
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hu ↦ ?_⟩
  · let v : MonoidAlgebra R G := s.hom 1
    have hv (g : G) : Representation.ofMulAction R G G g v = v := by
      simpa [v] using (Representation.IntertwiningMap.isIntertwining _ _ s.hom g (1 : R)).symm
    have hcoeff (g : G) : v.coeff g = v.coeff 1 := by
      simpa using TauCeti.coeff_smul_of_forall_ofMulAction_eq hv g 1
    have hsum : (MonoidAlgebra.basis G R).sumCoords v = 1 := by
      have h := congrArg (fun f ↦ f.hom (1 : R)) hs
      simp only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.id_apply] at h
      rwa [TauCeti.permutationAugmentation_apply] at h
    have hcard : (Nat.card G : R) * v.coeff 1 = 1 := by
      rw [Module.Basis.coe_sumCoords_of_fintype, LinearMap.sum_apply] at hsum
      simpa [Module.Basis.coord_apply, MonoidAlgebra.basis_repr, hcoeff,
        nsmul_eq_mul, ← Nat.card_eq_fintype_card] using hsum
    exact isUnit_iff_exists.mpr
      ⟨v.coeff 1, hcard, (Nat.cast_comm (Nat.card G) (v.coeff 1)).symm.trans hcard⟩
  · obtain ⟨u, hu⟩ := hu
    let φ : R →ₗ[R] MonoidAlgebra R G :=
      { toFun := fun r ↦ (r * ↑u⁻¹) • TauCeti.permutationSum R G
        map_add' := fun x y ↦ by rw [add_mul, add_smul]
        map_smul' := fun c x ↦ by simp [mul_assoc, mul_smul] }
    let s : Rep.trivial R G R ⟶ Rep.ofMulAction R G G :=
      Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ φ fun g r ↦ by simp [φ]
    refine ⟨s, Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun r ↦ ?_⟩
    change (s ≫ TauCeti.permutationAugmentation R G G).hom r = r
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    rw [TauCeti.permutationAugmentation_apply]
    have hs_apply : s.hom r = (r * ↑u⁻¹) • TauCeti.permutationSum R G := rfl
    rw [hs_apply, map_smul, TauCeti.sumCoords_basis_permutationSum, ← Nat.card_eq_fintype_card,
      ← hu, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]

/-- Over a nontrivial ring $R$ of characteristic $p$ dividing $|G|$, the regular augmentation
morphism `TauCeti.permutationAugmentation R G G` admits no $G$-equivariant right inverse. -/
theorem not_exists_section_permutationAugmentation_of_dvd_char [Nontrivial R] {p : ℕ} [CharP R p]
    (hp : p ∣ Nat.card G) :
    ¬ ∃ s : Rep.trivial R G R ⟶ Rep.ofMulAction R G G,
      s ≫ TauCeti.permutationAugmentation R G G = 𝟙 _ := by
  rw [exists_section_permutationAugmentation_iff_isUnit_card,
    (CharP.cast_eq_zero_iff R p (Nat.card G)).mpr hp]
  exact not_isUnit_zero

end AugmentationSection

/-- Over a nontrivial ring $R$ of characteristic $p$ dividing $m \ge 1$, the regular augmentation
morphism of `Multiplicative (ZMod m)` admits no equivariant right inverse. -/
theorem not_exists_section_permutationAugmentation_zmod_of_dvd_char {R : Type} [Ring R]
    [Nontrivial R] {p m : ℕ} [CharP R p] [NeZero m] (hp : p ∣ m) :
    ¬ ∃ s : Rep.trivial R (Multiplicative (ZMod m)) R ⟶
        Rep.ofMulAction R (Multiplicative (ZMod m)) (Multiplicative (ZMod m)),
      s ≫ TauCeti.permutationAugmentation R (Multiplicative (ZMod m))
        (Multiplicative (ZMod m)) = 𝟙 _ :=
  not_exists_section_permutationAugmentation_of_dvd_char (p := p)
    (by simpa [Nat.card_zmod] using hp)

end Rep

namespace Representation

/-- Over any nontrivial semiring $R$ and nontrivial group $G$, `Representation.ofMulAction R G G`
is not $G$-equivariantly equivalent to the trivial representation of $G$ on any $R$-module $M$. -/
theorem ofMulAction_self_not_equiv_trivial {R G M : Type*} [Semiring R] [Nontrivial R]
    [Group G] [Nontrivial G] [AddCommMonoid M] [Module R M] :
    ¬ Nonempty ((Representation.ofMulAction R G G).Equiv (Representation.trivial R G M)) := by
  rintro ⟨e⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g
    (MonoidAlgebra.single 1 1)
  have heq : (MonoidAlgebra.single g 1 : MonoidAlgebra R G) = MonoidAlgebra.single 1 1 :=
    e.injective (by simpa using h)
  have hcoeff := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff 1) heq
  simp [MonoidAlgebra.coeff_single, hg.symm] at hcoeff

end Representation

namespace MonoidAlgebra

section AugmentationPowMem

variable {R C : Type*} [Ring R] [Group C] {σ : C}

/-- For every positive exponent $k > 0$, $(\sigma - 1)^k \in R[C]$ lies in
`TauCeti.augmentationSubrepresentation R C C`. -/
theorem of_sub_one_pow_mem_augmentationSubrepresentation {k : ℕ} (hk : 0 < k) :
    (MonoidAlgebra.of R C σ - 1) ^ k ∈ TauCeti.augmentationSubrepresentation R C C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ', sub_one_mul, TauCeti.mem_augmentationSubrepresentation_iff, map_sub]
  have hmul : MonoidAlgebra.of R C σ * (MonoidAlgebra.of R C σ - 1) ^ m =
      Representation.ofMulAction R C C σ ((MonoidAlgebra.of R C σ - 1) ^ m) := by
    rw [MonoidAlgebra.of_apply, TauCeti.single_mul_eq_smul_ofMulAction, one_smul]
  rw [hmul, TauCeti.sumCoords_basis_ofMulAction, sub_self]

end AugmentationPowMem

section AugmentationBasis

variable {R C : Type*} [Ring R] [Group C] [Finite C] {σ : C}

/-- For a generator $\sigma$ of a finite cyclic group $C$, the augmentation of any $x \in R[C]$
coincides with its $0$-th coordinate in `TauCeti.MonoidAlgebra.basisSubOnePow`. -/
theorem sumCoords_basisSubOnePow_repr (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (x : MonoidAlgebra R C) :
    (MonoidAlgebra.basis C R).sumCoords x =
      (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x ⟨0, Nat.card_pos⟩ := by
  conv_lhs => rw [← (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).sum_repr x]
  rw [map_sum]
  have hterm (i : Fin (Nat.card C)) :
      (MonoidAlgebra.basis C R).sumCoords
          ((TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x i •
            TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ i) =
        if i = ⟨0, Nat.card_pos⟩ then
          (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x ⟨0, Nat.card_pos⟩ else 0 := by
    rw [map_smul, TauCeti.MonoidAlgebra.coe_basisSubOnePow, smul_eq_mul]
    by_cases hi : i = ⟨0, Nat.card_pos⟩
    · subst hi; simp [MonoidAlgebra.one_def]
    · rw [TauCeti.mem_augmentationSubrepresentation_iff.mp
        (of_sub_one_pow_mem_augmentationSubrepresentation (R := R) (σ := σ)
          (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))), mul_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']; simp

/-- An element $x \in R[C]$ of a finite cyclic group algebra ($C = \langle \sigma \rangle$)
belongs to the augmentation subrepresentation if and only if its $0$-th coordinate in
`TauCeti.MonoidAlgebra.basisSubOnePow` vanishes. -/
theorem mem_augmentationSubrepresentation_iff_repr_zero (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    {x : MonoidAlgebra R C} :
    x ∈ TauCeti.augmentationSubrepresentation R C C ↔
      (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x ⟨0, Nat.card_pos⟩ = 0 := by
  rw [TauCeti.mem_augmentationSubrepresentation_iff, sumCoords_basisSubOnePow_repr hσ]

/-- The explicit free left $R$-basis $\bigl((\sigma - 1)^{i+1}\bigr)_{0 \le i < |C| - 1}$ of the
regular augmentation subrepresentation of a finite cyclic group $C = \langle \sigma \rangle$. -/
noncomputable def basisAugmentationSubOnePow (hσ : ∀ x, x ∈ Subgroup.zpowers σ) :
    Module.Basis (Fin (Nat.card C - 1)) R
      (TauCeti.augmentationSubrepresentation R C C).toSubmodule := by
  let emb : Fin (Nat.card C - 1) ↪ Fin (Nat.card C) :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun i j h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  let v : Fin (Nat.card C - 1) → (TauCeti.augmentationSubrepresentation R C C).toSubmodule :=
    fun i ↦ ⟨(MonoidAlgebra.of R C σ - 1) ^ (i.1 + 1),
      of_sub_one_pow_mem_augmentationSubrepresentation (Nat.succ_pos i.1)⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · have hcomp : ((TauCeti.augmentationSubrepresentation R C C).toSubmodule.subtype ∘ v) =
        (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ) ∘ emb := by
      funext i
      change (MonoidAlgebra.of R C σ - 1) ^ (i.1 + 1) =
        TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ (emb i)
      rw [TauCeti.MonoidAlgebra.coe_basisSubOnePow]; rfl
    exact LinearIndependent.of_comp
      (TauCeti.augmentationSubrepresentation R C C).toSubmodule.subtype (by
        rw [hcomp]
        exact (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).linearIndependent.comp
          emb emb.injective)
  · rintro ⟨x, hx⟩ -
    have hx0 := (mem_augmentationSubrepresentation_iff_repr_zero hσ).mp hx
    have hsum := (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).sum_repr x
    have hsplit : (⟨x, hx⟩ : (TauCeti.augmentationSubrepresentation R C C).toSubmodule) =
        ∑ j : Fin (Nat.card C - 1),
          (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x (emb j) • v j := by
      apply Subtype.ext
      let f (i : Fin (Nat.card C)) : MonoidAlgebra R C :=
        (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x i •
          TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ i
      have hf_emb (j : Fin (Nat.card C - 1)) : f (emb j) =
          (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x (emb j) • (v j).1 := by
        change _ • TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ (emb j) = _
        rw [TauCeti.MonoidAlgebra.coe_basisSubOnePow]; rfl
      have hx' : x = ∑ j : Fin (Nat.card C - 1), f (emb j) := by
        conv_lhs => rw [← hsum]
        change ∑ i : Fin (Nat.card C), f i = ∑ j : Fin (Nat.card C - 1), f (emb j)
        rw [← Finset.sum_map Finset.univ emb]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        by_cases hk0 : k = ⟨0, Nat.card_pos⟩
        · subst hk0; dsimp only [f]; rw [hx0, zero_smul]
        · exfalso; apply hk
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
          refine Finset.mem_map.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; change (k.1 - 1) + 1 = k.1; omega
      change x = ↑(∑ j, (TauCeti.MonoidAlgebra.basisSubOnePow (R := R) hσ).repr x (emb j) • v j)
      rw [Submodule.coe_sum]
      exact hx'.trans (Finset.sum_congr rfl fun j _ ↦ (hf_emb j).trans (SetLike.val_smul ..).symm)
    rw [hsplit]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Coercing the `i`-th basis vector of `basisAugmentationSubOnePow hσ` to `MonoidAlgebra R C`
yields `(MonoidAlgebra.of R C σ - 1) ^ (i.1 + 1)`. -/
@[simp, grind =]
theorem coe_basisAugmentationSubOnePow_apply (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (i : Fin (Nat.card C - 1)) :
    (basisAugmentationSubOnePow (R := R) hσ i : MonoidAlgebra R C) =
      (MonoidAlgebra.of R C σ - 1) ^ (i.1 + 1) := by simp [basisAugmentationSubOnePow]

/-- Over any ring $R$, the underlying left $R$-submodule of the augmentation subrepresentation of
a finite cyclic group $C = \langle \sigma \rangle$ equals $R[C](\sigma - 1)$. -/
theorem toSubmodule_augmentationSubrepresentation_eq_range_mulRight
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) :
    (TauCeti.augmentationSubrepresentation R C C).toSubmodule =
      LinearMap.range (LinearMap.mulRight R (MonoidAlgebra.of R C σ - 1)) := by
  apply le_antisymm
  · intro x hx
    have hval := congrArg Subtype.val
      (((basisAugmentationSubOnePow (R := R) hσ).sum_repr ⟨x, hx⟩).symm)
    rw [Submodule.coe_sum] at hval
    simp only [SetLike.val_smul, coe_basisAugmentationSubOnePow_apply, pow_succ,
      ← smul_mul_assoc, ← Finset.sum_mul] at hval
    exact ⟨_, hval.symm⟩
  · rintro _ ⟨y, rfl⟩
    change y * (MonoidAlgebra.of R C σ - 1) ∈ TauCeti.augmentationSubrepresentation R C C
    rw [TauCeti.mem_augmentationSubrepresentation_iff, mul_sub, mul_one, map_sub, sub_eq_zero]
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb]
    | single g r => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

end AugmentationBasis

section CommRingAugmentationIdeal

variable {R C : Type*} [CommRing R] [Group C] [Finite C] {σ : C}

/-- Over a commutative ring $R$, the augmentation submodule of $C = \langle \sigma \rangle$
coincides with the principal ideal of $R[C]$ generated by $\sigma - 1$, restricted to $R$. -/
theorem toSubmodule_augmentationSubrepresentation_eq_ideal_span
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) :
    (TauCeti.augmentationSubrepresentation R C C).toSubmodule =
      (Ideal.span {MonoidAlgebra.of R C σ - 1}).restrictScalars R := by
  rw [toSubmodule_augmentationSubrepresentation_eq_range_mulRight hσ]; ext x
  rw [LinearMap.mem_range, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']; rfl

end CommRingAugmentationIdeal

end MonoidAlgebra

namespace Polynomial

open _root_.Polynomial (X)

/-- Over any commutative ring $R$ of prime characteristic $p$, $(X - 1)^{p^r - 1}$ expands in
$R[X]$ as the geometric partial sum $\sum_{j=0}^{p^r - 1} X^j$ for every $r \in \mathbb{N}$. -/
theorem X_sub_one_pow_prime_pow_sub_one {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] (r : ℕ) :
    (X - 1 : R[X]) ^ (p ^ r - 1) = ∑ j ∈ Finset.range (p ^ r), X ^ j := by
  have hp_pos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hzmod : (X - 1 : (ZMod p)[X]) ^ (p ^ r - 1) = ∑ j ∈ Finset.range (p ^ r), X ^ j := by
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : ZMod p)
    apply mul_right_cancel₀ hne
    rw [← pow_succ, Nat.sub_add_cancel hp_pos, sub_pow_char_pow, one_pow, geom_sum_mul]
  let φ : (ZMod p)[X] →+* R[X] := Polynomial.mapRingHom (ZMod.castHom (dvd_refl p) R)
  simpa [φ] using congrArg φ hzmod

end Polynomial

namespace Representation

section PrimePowZero

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {C : Type*} [Group C] {σ : C}

/-- For any group $C$ of prime-power cardinality $|C| = p^r$ and any representation $\rho$ of $C$
over a commutative ring $R$ of characteristic $p$, $(\rho(\sigma) - \mathrm{id}_V)^{p^r} = 0$. -/
theorem sub_id_pow_prime_pow_eq_zero {r : ℕ} (hcard : Nat.card C = p ^ r)
    {V : Type*} [AddCommGroup V] [Module R V] (ρ : Representation R C V) :
    (ρ σ - LinearMap.id) ^ (p ^ r) = 0 := by
  have hpow : (ρ σ) ^ (p ^ r) = 1 := by rw [← map_pow, ← hcard, pow_card_eq_one', map_one]
  let φ : R[X] →ₐ[R] Module.End R V := Polynomial.aeval (ρ σ)
  have hpol : ((Polynomial.X - 1 : R[X]) ^ (p ^ r)) = Polynomial.X ^ (p ^ r) - 1 := by
    have hz : ((Polynomial.X - 1 : (ZMod p)[X]) ^ (p ^ r)) = Polynomial.X ^ (p ^ r) - 1 := by
      rw [sub_pow_char_pow, one_pow]
    let ψ : (ZMod p)[X] →+* R[X] := Polynomial.mapRingHom (ZMod.castHom (dvd_refl p) R)
    simpa [ψ] using congrArg ψ hz
  simpa [φ, Module.End.one_eq_id, hpow] using congrArg φ hpol

end PrimePowZero

section PrimePowNorm

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {C : Type*} [Group C] {σ : C}

/-- For a finite cyclic group $C = \langle \sigma \rangle$ of prime-power order $|C| = p^r$ and
any representation $\rho$ of $C$ over a commutative ring $R$ of characteristic $p$, the
$(p^r - 1)$-st power of $\rho(\sigma) - \mathrm{id}_V$ equals the group norm $N_\rho$. -/
theorem sub_id_pow_prime_pow_sub_one_eq_norm [Fintype C] {r : ℕ} (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (hcard : Nat.card C = p ^ r) {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R C V) :
    (ρ σ - LinearMap.id) ^ (p ^ r - 1) = ρ.norm := by
  let φ : R[X] →ₐ[R] Module.End R V := Polynomial.aeval (ρ σ)
  have heval := congrArg φ (Polynomial.X_sub_one_pow_prime_pow_sub_one (p := p) (R := R) r)
  simp only [φ, map_pow, map_sub, map_one, Polynomial.aeval_X, map_sum,
    Module.End.one_eq_id] at heval
  rw [heval, Finset.sum_congr rfl fun j _ ↦ (map_pow ρ σ j).symm]
  have hord : orderOf σ = p ^ r := (orderOf_eq_card_of_forall_mem_zpowers hσ).trans hcard
  rw [← hord, TauCeti.sum_range_orderOf_eq_sum σ hσ (fun g ↦ ρ g)]; rfl

/-- Over a nontrivial commutative ring $R$ of characteristic $p$, the $(p^r - 1)$-st power of
$\rho_{\mathrm{reg}}(\sigma) - \mathrm{id}_{R[C]}$ on $R[C]$ ($C = \langle \sigma \rangle$,
$|C| = p^r$) is nonzero. -/
theorem ofMulAction_sub_id_pow_prime_pow_sub_one_ne_zero [Finite C] [Nontrivial R] {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) :
    (Representation.ofMulAction R C C σ - LinearMap.id) ^ (p ^ r - 1) ≠ 0 := by
  let _ := Fintype.ofFinite C
  rw [sub_id_pow_prime_pow_sub_one_eq_norm hσ hcard]
  intro h
  have h1 := congrArg (fun (f : Module.End R (MonoidAlgebra R C)) ↦
    (f (MonoidAlgebra.single 1 1)).coeff 1) h
  simp only [LinearMap.zero_apply, MonoidAlgebra.coeff_zero, TauCeti.coeff_norm_ofMulAction] at h1
  have hsum : (∑ g : C, (MonoidAlgebra.single (1 : C) (1 : R)).coeff (g • (1 : C))) = 1 := by
    classical simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact one_ne_zero (hsum ▸ h1)

/-- Over a nontrivial commutative ring $R$ of characteristic $p$, a power
$(\rho_{\mathrm{reg}}(\sigma) - \mathrm{id}_{R[C]})^k$ vanishes on $R[C]$ for a cyclic group
$C = \langle \sigma \rangle$ of order $p^r$ if and only if $p^r \le k$. -/
theorem ofMulAction_sub_id_pow_eq_zero_iff [Finite C] [Nontrivial R] {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) (k : ℕ) :
    (Representation.ofMulAction R C C σ - LinearMap.id) ^ k = 0 ↔ p ^ r ≤ k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · by_contra! hlt
    have hpow : (Representation.ofMulAction R C C σ - LinearMap.id) ^ (p ^ r - 1) = 0 := by
      rw [← Nat.add_sub_of_le (Nat.le_sub_one_of_lt hlt), pow_add, hk, zero_mul]
    exact ofMulAction_sub_id_pow_prime_pow_sub_one_ne_zero hσ hcard hpow
  · rw [← Nat.add_sub_of_le hk, pow_add, sub_id_pow_prime_pow_eq_zero hcard, zero_mul]

end PrimePowNorm

section UnipotentFiltration

variable {R C V : Type*} [CommRing R] [Group C] [AddCommGroup V] [Module R V]

private theorem commute_apply_sub_id_pow (ρ : Representation R C V) {σ : C}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (g : C) (k : ℕ) :
    Commute (ρ g) ((ρ σ - LinearMap.id) ^ k) := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
  have hcomm_σ : Commute (ρ σ) ((ρ σ - LinearMap.id) ^ k) :=
    ((Commute.refl (ρ σ)).sub_right (Commute.one_right (ρ σ))).pow_right k
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]; exact hcomm_σ.pow_left n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, map_pow]
    have heq : (ρ σ) * (ρ σ⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have heq' : (ρ σ⁻¹) * (ρ σ) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hinv : Commute (ρ σ⁻¹) ((ρ σ - LinearMap.id) ^ k) := by
      calc
        ρ σ⁻¹ * (ρ σ - LinearMap.id) ^ k
          = ρ σ⁻¹ * (ρ σ - LinearMap.id) ^ k * (ρ σ * ρ σ⁻¹) := by rw [heq, mul_one]
        _ = ρ σ⁻¹ * ((ρ σ - LinearMap.id) ^ k * ρ σ) * ρ σ⁻¹ := by simp only [mul_assoc]
        _ = ρ σ⁻¹ * (ρ σ * (ρ σ - LinearMap.id) ^ k) * ρ σ⁻¹ := by rw [hcomm_σ.eq]
        _ = (ρ σ⁻¹ * ρ σ) * (ρ σ - LinearMap.id) ^ k * ρ σ⁻¹ := by simp only [mul_assoc]
        _ = (ρ σ - LinearMap.id) ^ k * ρ σ⁻¹ := by rw [heq', one_mul]
    exact hinv.pow_left (n + 1)

/-- The kernel $\ker((\rho(\sigma) - \mathrm{id}_V)^k)$ is stable under every $g \in C$ when
$C = \langle \sigma \rangle$. -/
theorem apply_mem_ker_sub_id_pow (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) (g : C) ⦃v : V⦄
    (hv : v ∈ LinearMap.ker ((ρ σ - LinearMap.id) ^ k)) :
    ρ g v ∈ LinearMap.ker ((ρ σ - LinearMap.id) ^ k) := by
  rw [LinearMap.mem_ker] at hv ⊢
  calc
    (((ρ σ - LinearMap.id) ^ k : Module.End R V)) (ρ g v)
      = (((ρ σ - LinearMap.id) ^ k * ρ g : Module.End R V)) v := (mul_apply_eq_comp _ _ v).symm
    _ = ((ρ g * (ρ σ - LinearMap.id) ^ k : Module.End R V)) v := by
      rw [(commute_apply_sub_id_pow ρ hσ g k).symm.eq]
    _ = ρ g ((((ρ σ - LinearMap.id) ^ k : Module.End R V)) v) := mul_apply_eq_comp _ _ v
    _ = 0 := by rw [hv, map_zero]

/-- The image $\mathrm{im}((\rho(\sigma) - \mathrm{id}_V)^k)$ is stable under every $g \in C$ when
$C = \langle \sigma \rangle$. -/
theorem apply_mem_range_sub_id_pow (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) (g : C) ⦃v : V⦄
    (hv : v ∈ LinearMap.range ((ρ σ - LinearMap.id) ^ k)) :
    ρ g v ∈ LinearMap.range ((ρ σ - LinearMap.id) ^ k) := by
  rcases LinearMap.mem_range.mp hv with ⟨w, rfl⟩
  refine LinearMap.mem_range.mpr ⟨ρ g w, ?_⟩
  calc
    (((ρ σ - LinearMap.id) ^ k : Module.End R V)) (ρ g w)
      = (((ρ σ - LinearMap.id) ^ k * ρ g : Module.End R V)) w := (mul_apply_eq_comp _ _ w).symm
    _ = ((ρ g * (ρ σ - LinearMap.id) ^ k : Module.End R V)) w := by
      rw [(commute_apply_sub_id_pow ρ hσ g k).symm.eq]
    _ = ρ g ((((ρ σ - LinearMap.id) ^ k : Module.End R V)) w) := mul_apply_eq_comp _ _ w

/-- The $k$-th unipotent kernel subrepresentation $K_k(\rho) = \ker((\rho(\sigma) -
\mathrm{id}_V)^k)$ of a representation $\rho$ of a cyclic group $C = \langle \sigma \rangle$. -/
def unipotentKerSubrep (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) : Subrepresentation ρ where
  toSubmodule := LinearMap.ker ((ρ σ - LinearMap.id) ^ k)
  apply_mem_toSubmodule := apply_mem_ker_sub_id_pow ρ σ hσ k

/-- The $k$-th unipotent image subrepresentation $I_k(\rho) = \mathrm{im}((\rho(\sigma) -
\mathrm{id}_V)^k)$ of a representation $\rho$ of a cyclic group $C = \langle \sigma \rangle$. -/
def unipotentRangeSubrep (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) : Subrepresentation ρ where
  toSubmodule := LinearMap.range ((ρ σ - LinearMap.id) ^ k)
  apply_mem_toSubmodule := apply_mem_range_sub_id_pow ρ σ hσ k

/-- The underlying submodule of `unipotentKerSubrep ρ σ hσ k` is
`LinearMap.ker ((ρ σ - LinearMap.id) ^ k)`. -/
@[simp]
theorem toSubmodule_unipotentKerSubrep (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) :
    (unipotentKerSubrep ρ σ hσ k).toSubmodule = LinearMap.ker ((ρ σ - LinearMap.id) ^ k) := (rfl)

/-- Definitional expansion of `PaperLib.Representation.unipotentKerSubrep`. -/
theorem unipotentKerSubrep_def (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) : unipotentKerSubrep ρ σ hσ k =
      ⟨LinearMap.ker ((ρ σ - LinearMap.id) ^ k), apply_mem_ker_sub_id_pow ρ σ hσ k⟩ := (rfl)

/-- A vector `v` lies in `unipotentKerSubrep ρ σ hσ k` if and only if
`((ρ σ - LinearMap.id) ^ k) v = 0`. -/
@[simp, grind =]
theorem mem_unipotentKerSubrep_iff (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) {v : V} :
    v ∈ unipotentKerSubrep ρ σ hσ k ↔ (((ρ σ - LinearMap.id) ^ k : Module.End R V)) v = 0 :=
  Iff.rfl

/-- The underlying submodule of `unipotentRangeSubrep ρ σ hσ k` is
`LinearMap.range ((ρ σ - LinearMap.id) ^ k)`. -/
@[simp]
theorem toSubmodule_unipotentRangeSubrep (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) :
    (unipotentRangeSubrep ρ σ hσ k).toSubmodule = LinearMap.range ((ρ σ - LinearMap.id) ^ k) :=
  (rfl)

/-- Definitional expansion of `PaperLib.Representation.unipotentRangeSubrep`. -/
theorem unipotentRangeSubrep_def (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) : unipotentRangeSubrep ρ σ hσ k =
      ⟨LinearMap.range ((ρ σ - LinearMap.id) ^ k), apply_mem_range_sub_id_pow ρ σ hσ k⟩ := (rfl)

/-- A vector `v` lies in `unipotentRangeSubrep ρ σ hσ k` if and only if it belongs to the image of
`(ρ σ - LinearMap.id) ^ k`. -/
@[grind =]
theorem mem_unipotentRangeSubrep_iff (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (k : ℕ) {v : V} : v ∈ unipotentRangeSubrep ρ σ hσ k ↔
      ∃ w : V, (((ρ σ - LinearMap.id) ^ k : Module.End R V)) w = v := Iff.rfl

/-- The `0`-th unipotent kernel subrepresentation `unipotentKerSubrep ρ σ hσ 0` is `⊥`. -/
@[simp]
theorem unipotentKerSubrep_zero (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) : unipotentKerSubrep ρ σ hσ 0 = ⊥ :=
  Subrepresentation.toSubmodule_injective <| by
    rw [toSubmodule_unipotentKerSubrep, pow_zero, Module.End.one_eq_id, LinearMap.ker_id,
      Subrepresentation.toSubmodule_bot]

/-- The first unipotent kernel submodule $K_1(\rho)$ coincides with the $C$-invariants $V^C$. -/
theorem toSubmodule_unipotentKerSubrep_one (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) :
    (unipotentKerSubrep ρ σ hσ 1).toSubmodule = ρ.invariants := by
  ext v; simpa [sub_eq_zero] using (ρ.mem_invariants_iff_of_forall_mem_zpowers σ hσ v).symm

/-- The `0`-th unipotent image subrepresentation `unipotentRangeSubrep ρ σ hσ 0` is `⊤`. -/
@[simp]
theorem unipotentRangeSubrep_zero (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) : unipotentRangeSubrep ρ σ hσ 0 = ⊤ :=
  Subrepresentation.toSubmodule_injective <| by
    rw [toSubmodule_unipotentRangeSubrep, pow_zero, Module.End.one_eq_id, LinearMap.range_id,
      Subrepresentation.toSubmodule_top]

/-- The unipotent kernel subrepresentations $k \mapsto K_k(\rho)$ form an ascending chain. -/
theorem unipotentKerSubrep_mono (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) : Monotone (unipotentKerSubrep ρ σ hσ) := by
  intro i j hij v hv
  rw [mem_unipotentKerSubrep_iff] at hv ⊢
  rw [← Nat.sub_add_cancel hij, pow_add, mul_apply_eq_comp, hv, map_zero]

/-- The unipotent image subrepresentations $k \mapsto I_k(\rho)$ form a descending chain. -/
theorem unipotentRangeSubrep_anti (ρ : Representation R C V) (σ : C)
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) : Antitone (unipotentRangeSubrep ρ σ hσ) := by
  intro i j hij v hv
  rcases (mem_unipotentRangeSubrep_iff ρ σ hσ j).mp hv with ⟨w, rfl⟩
  refine (mem_unipotentRangeSubrep_iff ρ σ hσ i).mpr
    ⟨(((ρ σ - LinearMap.id) ^ (j - i) : Module.End R V)) w, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le hij]

end UnipotentFiltration

section RegularShift

variable {K C : Type*} [CommRing K] [Group C] {σ : C}

private theorem ofMulAction_sub_id_pow_apply (k : ℕ) (x : MonoidAlgebra K C) :
    (((Representation.ofMulAction K C C σ - LinearMap.id) ^ k :
      Module.End K (MonoidAlgebra K C))) x = (MonoidAlgebra.of K C σ - 1) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, LinearMap.id_apply,
      pow_succ', mul_assoc, sub_one_mul]
    congr 1; rw [MonoidAlgebra.of_apply, TauCeti.single_mul_eq_smul_ofMulAction, one_smul]

end RegularShift

section RegularSubrepBound

variable {K C : Type*} [Field K] [Group C] [Finite C]

/-- Every subrepresentation of $K[C]$ ($C$ finite, $K$ a field) has dimension at most $|C|$. -/
theorem finrank_subrepresentation_ofMulAction_le
    (W : Subrepresentation (Representation.ofMulAction K C C)) :
    Module.finrank K W.toSubmodule ≤ Nat.card C := by
  let _ := Fintype.ofFinite C
  have : FiniteDimensional K (MonoidAlgebra K C) :=
    Module.Finite.of_basis (MonoidAlgebra.basis C K)
  exact (Submodule.finrank_le W.toSubmodule).trans_eq <|
    (Module.finrank_eq_card_basis (MonoidAlgebra.basis C K)).trans Nat.card_eq_fintype_card.symm

end RegularSubrepBound

section JordanPowZero

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {C : Type*} [Group C] {σ : C}

private theorem of_sub_one_pow_eq_zero_of_ge {r : ℕ} (hcard : Nat.card C = p ^ r)
    {m : ℕ} (hm : p ^ r ≤ m) : (MonoidAlgebra.of K C σ - 1) ^ m = 0 := by
  have h1 := ofMulAction_sub_id_pow_apply (K := K) (σ := σ) m 1
  rw [mul_one] at h1
  rw [← h1, ← Nat.add_sub_of_le hm, pow_add, sub_id_pow_prime_pow_eq_zero hcard, zero_mul,
    LinearMap.zero_apply]

end JordanPowZero

section JordanLattice

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  {C : Type*} [Group C] [Finite C] {σ : C}

private theorem ker_ofMulAction_sub_id_pow_eq_span {r : ℕ} (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (hcard : Nat.card C = p ^ r) {k : ℕ} (hk : k ≤ p ^ r) :
    LinearMap.ker (((Representation.ofMulAction K C C σ - LinearMap.id) ^ k :
      Module.End K (MonoidAlgebra K C))) =
      Submodule.span K (Set.range fun j : Fin k ↦
        (MonoidAlgebra.of K C σ - 1) ^ (p ^ r - k + j.1)) := by
  let _ := Fintype.ofFinite C
  let b := TauCeti.MonoidAlgebra.basisSubOnePow (R := K) hσ
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, ofMulAction_sub_id_pow_apply] at hx
    have hsum := b.sum_repr x
    have hmul : (MonoidAlgebra.of K C σ - 1) ^ k * x =
        ∑ i : Fin (Nat.card C), b.repr x i • (MonoidAlgebra.of K C σ - 1) ^ (k + i.1) := by
      conv_lhs => rw [← hsum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show b i = (MonoidAlgebra.of K C σ - 1) ^ i.1 by
        rw [TauCeti.MonoidAlgebra.coe_basisSubOnePow], mul_smul_comm, ← pow_add]
    have hlow (i : Fin (Nat.card C)) (hi : i.1 < p ^ r - k) : b.repr x i = 0 := by
      let idx : Fin (Nat.card C) := ⟨k + i.1, by omega⟩
      have hrepr0 : b.repr ((MonoidAlgebra.of K C σ - 1) ^ k * x) idx = 0 := by
        rw [hx, map_zero, Finsupp.zero_apply]
      rw [hmul, map_sum, Finsupp.finsetSum_apply] at hrepr0
      have hterm (m : Fin (Nat.card C)) :
          (b.repr (b.repr x m • (MonoidAlgebra.of K C σ - 1) ^ (k + m.1))) idx =
            if m = i then b.repr x i else 0 := by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
        by_cases hmi : k + m.1 < p ^ r
        · rw [show (MonoidAlgebra.of K C σ - 1) ^ (k + m.1) = b ⟨k + m.1, by omega⟩ by
            rw [TauCeti.MonoidAlgebra.coe_basisSubOnePow], b.repr_self, Finsupp.single_apply]
          by_cases heq : m = i
          · subst heq; simp [idx]
          · have hne : (⟨k + m.1, by omega⟩ : Fin (Nat.card C)) ≠ idx := fun h ↦
              heq (Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega))
            simp [hne, heq]
        · rw [of_sub_one_pow_eq_zero_of_ge hcard (not_lt.mp hmi), map_zero, Finsupp.zero_apply,
            mul_zero, ite_eq_right_iff.mpr fun h ↦ by subst h; omega]
      rwa [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h] at hrepr0
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.1 < p ^ r - k
    · rw [hlow i hi, zero_smul]; exact Submodule.zero_mem _
    · let j : Fin k := ⟨i.1 - (p ^ r - k), by have := i.2; omega⟩
      have hij : b i = (MonoidAlgebra.of K C σ - 1) ^ (p ^ r - k + j.1) := by
        rw [show b i = (MonoidAlgebra.of K C σ - 1) ^ i.1 by
          rw [TauCeti.MonoidAlgebra.coe_basisSubOnePow]]
        congr 1; change i.1 = p ^ r - k + (i.1 - (p ^ r - k)); omega
      rw [hij]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ofMulAction_sub_id_pow_apply, ← pow_add]
    exact of_sub_one_pow_eq_zero_of_ge hcard (by omega)

private theorem range_ofMulAction_sub_id_pow_eq_span {r : ℕ} (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (hcard : Nat.card C = p ^ r) {k : ℕ} (hk : k ≤ p ^ r) :
    LinearMap.range (((Representation.ofMulAction K C C σ - LinearMap.id) ^ k :
      Module.End K (MonoidAlgebra K C))) =
      Submodule.span K (Set.range fun j : Fin (p ^ r - k) ↦
        (MonoidAlgebra.of K C σ - 1) ^ (k + j.1)) := by
  let _ := Fintype.ofFinite C
  let b := TauCeti.MonoidAlgebra.basisSubOnePow (R := K) hσ
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [ofMulAction_sub_id_pow_apply, ← b.sum_repr x, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [show b i = (MonoidAlgebra.of K C σ - 1) ^ i.1 by
      rw [TauCeti.MonoidAlgebra.coe_basisSubOnePow], mul_smul_comm, ← pow_add]
    by_cases hi : i.1 < p ^ r - k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
    · rw [of_sub_one_pow_eq_zero_of_ge hcard (by omega), smul_zero]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨(MonoidAlgebra.of K C σ - 1) ^ j.1, by rw [ofMulAction_sub_id_pow_apply, ← pow_add]⟩

/-- Over a field $K$ of characteristic $p$, for a finite cyclic group $C = \langle \sigma \rangle$
of order $p^r$, $\dim_K K_d(\rho_{\mathrm{reg}}) = \min(d, p^r)$. -/
theorem finrank_unipotentKerSubrep_ofMulAction {r : ℕ} (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (hcard : Nat.card C = p ^ r) (d : ℕ) :
    Module.finrank K
        (unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ d).toSubmodule =
      min d (p ^ r) := by
  by_cases hd : d ≤ p ^ r
  · rw [toSubmodule_unipotentKerSubrep, ker_ofMulAction_sub_id_pow_eq_span hσ hcard hd]
    let emb : Fin d ↪ Fin (Nat.card C) :=
      ⟨fun j ↦ ⟨p ^ r - d + j.1, by omega⟩, fun i j h ↦
        Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have hind : LinearIndependent K (fun j : Fin d ↦
        (MonoidAlgebra.of K C σ - 1) ^ (p ^ r - d + j.1)) := by
      have hcomp : (fun j : Fin d ↦ (MonoidAlgebra.of K C σ - 1) ^ (p ^ r - d + j.1)) =
          (TauCeti.MonoidAlgebra.basisSubOnePow (R := K) hσ) ∘ emb := by
        funext j; rw [Function.comp_apply, TauCeti.MonoidAlgebra.coe_basisSubOnePow]; rfl
      rw [hcomp]
      exact (TauCeti.MonoidAlgebra.basisSubOnePow (R := K) hσ).linearIndependent.comp
        emb emb.injective
    rw [finrank_span_eq_card hind, Fintype.card_fin, Nat.min_eq_left hd]
  · have hge : p ^ r ≤ d := le_of_not_ge hd
    have hzero : (((Representation.ofMulAction K C C σ - LinearMap.id) ^ d :
        Module.End K (MonoidAlgebra K C))) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, sub_id_pow_prime_pow_eq_zero hcard, zero_mul]
    rw [toSubmodule_unipotentKerSubrep, hzero, LinearMap.ker_zero, finrank_top,
      Module.finrank_eq_card_basis (TauCeti.MonoidAlgebra.basisSubOnePow (R := K) hσ),
      Fintype.card_fin, hcard, Nat.min_eq_right hge]

/-- Over a field $K$ of characteristic $p$, for $|C| = p^r$ and $0 \le k \le p^r$,
$I_k(\rho_{\mathrm{reg}}) = K_{p^r - k}(\rho_{\mathrm{reg}})$. -/
theorem unipotentRangeSubrep_eq_unipotentKerSubrep_ofMulAction {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) {k : ℕ} (hk : k ≤ p ^ r) :
    unipotentRangeSubrep (Representation.ofMulAction K C C) σ hσ k =
      unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ (p ^ r - k) := by
  refine Subrepresentation.toSubmodule_injective ?_
  rw [toSubmodule_unipotentRangeSubrep, toSubmodule_unipotentKerSubrep,
    range_ofMulAction_sub_id_pow_eq_span hσ hcard hk,
    ker_ofMulAction_sub_id_pow_eq_span hσ hcard (Nat.sub_le (p ^ r) k)]; simp [Nat.sub_sub_self hk]

/-- Over a field $K$ of characteristic $p$, for $|C| = p^r$ and $0 \le k \le p^r$,
$\dim_K I_k(\rho_{\mathrm{reg}}) = p^r - k$. -/
theorem finrank_unipotentRangeSubrep_ofMulAction {r : ℕ} (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (hcard : Nat.card C = p ^ r) {k : ℕ} (hk : k ≤ p ^ r) :
    Module.finrank K
        (unipotentRangeSubrep (Representation.ofMulAction K C C) σ hσ k).toSubmodule =
      p ^ r - k := by
  rw [unipotentRangeSubrep_eq_unipotentKerSubrep_ofMulAction hσ hcard hk,
    finrank_unipotentKerSubrep_ofMulAction hσ hcard, Nat.min_eq_left (Nat.sub_le _ _)]

/-- Over a field $K$ of characteristic $p$, every subrepresentation $W$ of $K[C]$
($C = \langle \sigma \rangle$, $|C| = p^r$) equals $K_{\dim_K W}(\rho_{\mathrm{reg}})$. -/
theorem eq_unipotentKerSubrep_finrank_ofMulAction {r : ℕ} (hσ : ∀ x, x ∈ Subgroup.zpowers σ)
    (hcard : Nat.card C = p ^ r) (W : Subrepresentation (Representation.ofMulAction K C C)) :
    W = unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ
      (Module.finrank K W.toSubmodule) := by
  let _ := Fintype.ofFinite C
  have : FiniteDimensional K (MonoidAlgebra K C) :=
    Module.Finite.of_basis (MonoidAlgebra.basis C K)
  set N : Module.End K (MonoidAlgebra K C) :=
    Representation.ofMulAction K C C σ - LinearMap.id
  have hNW (x : MonoidAlgebra K C) (hx : x ∈ W.toSubmodule) : N x ∈ W.toSubmodule :=
    W.toSubmodule.sub_mem (W.apply_mem_toSubmodule σ hx) hx
  let NW : Module.End K W.toSubmodule := N.restrict hNW
  have hNW_pow (m : ℕ) (x : W.toSubmodule) : ((NW ^ m) x : MonoidAlgebra K C) = (N ^ m) x.1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.coe_restrict_apply, ih, pow_succ']; rfl
  have hnil : IsNilpotent NW := ⟨p ^ r, LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [hNW_pow, sub_id_pow_prime_pow_eq_zero hcard]; rfl⟩
  have hpow_dim : NW ^ Module.finrank K W.toSubmodule = 0 := by
    have hae := LinearMap.aeval_self_charpoly NW
    rwa [hnil.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at hae
  have hle : W.toSubmodule ≤
      (unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ
        (Module.finrank K W.toSubmodule)).toSubmodule := fun x hx ↦ by
    rw [toSubmodule_unipotentKerSubrep, LinearMap.mem_ker]
    exact (hNW_pow _ ⟨x, hx⟩).symm.trans
      (congrArg Subtype.val (LinearMap.congr_fun hpow_dim ⟨x, hx⟩))
  refine Subrepresentation.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle ?_)
  rw [finrank_unipotentKerSubrep_ofMulAction hσ hcard,
    Nat.min_eq_left (hcard ▸ finrank_subrepresentation_ofMulAction_le W)]

/-- The dimension map $W \mapsto \dim_K W$ is an order isomorphism from the subrepresentation
lattice of $K[C]$ onto $\mathrm{Fin}(p^r + 1)$ when $C = \langle \sigma \rangle$ has order $p^r$
and $\mathrm{char}(K) = p$, with inverse $d \mapsto K_d(\rho_{\mathrm{reg}})$. -/
noncomputable def subrepresentationOfMulActionOrderIsoFin {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) :
    Subrepresentation (Representation.ofMulAction K C C) ≃o Fin (p ^ r + 1) where
  toFun W := ⟨Module.finrank K W.toSubmodule,
    Nat.lt_succ_of_le (hcard ▸ finrank_subrepresentation_ofMulAction_le W)⟩
  invFun d := unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ d.1
  left_inv W := (eq_unipotentKerSubrep_finrank_ofMulAction hσ hcard W).symm
  right_inv d := Fin.ext <| by
    simp [finrank_unipotentKerSubrep_ofMulAction hσ hcard, Nat.le_of_lt_succ d.2]
  map_rel_iff' {W₁ W₂} := by
    have : FiniteDimensional K (MonoidAlgebra K C) :=
      Module.Finite.of_basis (MonoidAlgebra.basis C K)
    refine ⟨fun h ↦ ?_, fun h ↦
      Submodule.finrank_mono (Subrepresentation.toSubmodule_le_toSubmodule.mpr h)⟩
    rw [eq_unipotentKerSubrep_finrank_ofMulAction hσ hcard W₁,
      eq_unipotentKerSubrep_finrank_ofMulAction hσ hcard W₂]
    exact unipotentKerSubrep_mono _ σ hσ (Fin.le_iff_val_le_val.mp h)

/-- Applying `subrepresentationOfMulActionOrderIsoFin` to `W` returns
`Module.finrank K W.toSubmodule` as an element of `Fin (p ^ r + 1)`. -/
@[simp]
theorem subrepresentationOfMulActionOrderIsoFin_apply {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r)
    (W : Subrepresentation (Representation.ofMulAction K C C)) :
    subrepresentationOfMulActionOrderIsoFin (K := K) hσ hcard W =
      ⟨Module.finrank K W.toSubmodule,
        Nat.lt_succ_of_le (hcard ▸ finrank_subrepresentation_ofMulAction_le W)⟩ := (rfl)

/-- The natural-number value of `subrepresentationOfMulActionOrderIsoFin hσ hcard W` is
`Module.finrank K W.toSubmodule`. -/
theorem coe_subrepresentationOfMulActionOrderIsoFin_apply {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r)
    (W : Subrepresentation (Representation.ofMulAction K C C)) :
    (subrepresentationOfMulActionOrderIsoFin (K := K) hσ hcard W : ℕ) =
      Module.finrank K W.toSubmodule := (rfl)

/-- The inverse of `subrepresentationOfMulActionOrderIsoFin` sends `d` to the `d`-th unipotent
kernel subrepresentation of `Representation.ofMulAction K C C`. -/
@[simp]
theorem subrepresentationOfMulActionOrderIsoFin_symm_apply {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) (d : Fin (p ^ r + 1)) :
    (subrepresentationOfMulActionOrderIsoFin (K := K) hσ hcard).symm d =
      unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ d.1 := (rfl)

/-- Over a field $K$ of characteristic $p$, the subrepresentations of $K[C]$ ($C = \langle \sigma
\rangle$, $|C| = p^r$) are totally ordered by inclusion (uniseriality). -/
theorem subrepresentation_ofMulAction_le_or_le {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r)
    (U W : Subrepresentation (Representation.ofMulAction K C C)) : U ≤ W ∨ W ≤ U := by
  let e := subrepresentationOfMulActionOrderIsoFin (K := K) hσ hcard
  exact (le_total (e U) (e W)).imp e.le_iff_le.mp e.le_iff_le.mp

/-- A subrepresentation $W$ of $K[C]$ ($|C| = p^r$, $\mathrm{char}(K) = p$) is nonzero if and only
if it contains the invariant socle line $K_1(\rho_{\mathrm{reg}})$. -/
theorem subrepresentation_ofMulAction_ne_bot_iff_unipotentKerSubrep_one_le {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r)
    (W : Subrepresentation (Representation.ofMulAction K C C)) :
    W ≠ ⊥ ↔ unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ 1 ≤ W := by
  let e := subrepresentationOfMulActionOrderIsoFin (K := K) hσ hcard
  have hp_pos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have he0 : e ⊥ = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by
    rw [coe_subrepresentationOfMulActionOrderIsoFin_apply, Subrepresentation.toSubmodule_bot,
      finrank_bot])
  have he1 : e.symm ⟨1, Nat.succ_lt_succ hp_pos⟩ =
      unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ 1 :=
    subrepresentationOfMulActionOrderIsoFin_symm_apply hσ hcard ⟨1, Nat.succ_lt_succ hp_pos⟩
  rw [← e.injective.ne_iff, he0, ← he1, e.symm_apply_le]
  exact ⟨fun h ↦ Fin.le_iff_val_le_val.mpr (Nat.pos_of_ne_zero fun h0 ↦ h (Fin.ext h0)),
    fun h h0 ↦ by have hv := Fin.le_iff_val_le_val.mp (h0 ▸ h); simp at hv⟩

/-- Indecomposability of $K[C]$ ($|C| = p^r$, $\mathrm{char}(K) = p$): the intersection of any two
nonzero subrepresentations of $K[C]$ is nonzero. -/
theorem subrepresentation_ofMulAction_inf_ne_bot {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r)
    {U W : Subrepresentation (Representation.ofMulAction K C C)} (hU : U ≠ ⊥) (hW : W ≠ ⊥) :
    U ⊓ W ≠ ⊥ := by
  rw [subrepresentation_ofMulAction_ne_bot_iff_unipotentKerSubrep_one_le hσ hcard] at hU hW ⊢
  exact le_inf hU hW

/-- Indecomposability of $K[C]$ ($|C| = p^r$, $\mathrm{char}(K) = p$) in complement form: $K[C]$
admits no pair of nonzero complementary subrepresentations. -/
theorem not_exists_isCompl_subrepresentation_ofMulAction {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) :
    ¬ ∃ U W : Subrepresentation (Representation.ofMulAction K C C),
      U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W :=
  fun ⟨_, _, hU, hW, hc⟩ ↦ subrepresentation_ofMulAction_inf_ne_bot hσ hcard hU hW hc.inf_eq_bot

/-- Reducibility of $K[C]$ ($|C| = p^r$, $\mathrm{char}(K) = p$) for $r \ge 1$: the regular
representation of a nontrivial cyclic $p$-group in characteristic $p$ is not irreducible. -/
theorem not_isIrreducible_ofMulAction_of_one_le {r : ℕ}
    (hσ : ∀ x, x ∈ Subgroup.zpowers σ) (hcard : Nat.card C = p ^ r) (hr : 1 ≤ r) :
    ¬ (Representation.ofMulAction K C C).IsIrreducible := by
  intro hirr
  have h1_lt : 1 < p ^ r :=
    lt_of_lt_of_le (by simpa using (Fact.out : p.Prime).one_lt)
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr)
  let W := unipotentKerSubrep (Representation.ofMulAction K C C) σ hσ 1
  have hdimW : Module.finrank K W.toSubmodule = 1 := by
    rw [finrank_unipotentKerSubrep_ofMulAction hσ hcard, Nat.min_eq_left h1_lt.le]
  rcases eq_bot_or_eq_top W with hbot | htop
  · rw [hbot, Subrepresentation.toSubmodule_bot, finrank_bot] at hdimW; exact zero_ne_one hdimW
  · rw [htop, Subrepresentation.toSubmodule_top, finrank_top,
      Module.finrank_eq_card_basis (TauCeti.MonoidAlgebra.basisSubOnePow (R := K) hσ),
      Fintype.card_fin, hcard] at hdimW
    exact h1_lt.ne' hdimW

end JordanLattice

section ZModPrimeWitness

variable (p : ℕ) [Fact p.Prime]

/-- Concrete order isomorphism between the subrepresentation lattice of `Multiplicative (ZMod p)`
over `ZMod p` and the chain `Fin (p + 1)`. -/
noncomputable def subrepresentationOfMulActionZModOrderIsoFin :
    Subrepresentation
      (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p))
        (Multiplicative (ZMod p))) ≃o Fin (p + 1) :=
  (subrepresentationOfMulActionOrderIsoFin (K := ZMod p) (p := p) (r := 1)
    Multiplicative.mem_zpowers_ofAdd_one (by simp)).trans
    (Fin.castOrderIso (by rw [pow_one]))

/-- The natural-number value of `subrepresentationOfMulActionZModOrderIsoFin p W` is
`Module.finrank (ZMod p) W.toSubmodule`. -/
@[simp]
theorem coe_subrepresentationOfMulActionZModOrderIsoFin_apply
    (W : Subrepresentation
      (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p))
        (Multiplicative (ZMod p)))) :
    (subrepresentationOfMulActionZModOrderIsoFin p W : ℕ) = Module.finrank (ZMod p) W.toSubmodule :=
  (rfl)

/-- The inverse of `subrepresentationOfMulActionZModOrderIsoFin p` sends `d` to the `d`-th
unipotent kernel subrepresentation of `Representation.ofMulAction (ZMod p)` on
`Multiplicative (ZMod p)`. -/
@[simp]
theorem subrepresentationOfMulActionZModOrderIsoFin_symm_apply (d : Fin (p + 1)) :
    (subrepresentationOfMulActionZModOrderIsoFin p).symm d =
      unipotentKerSubrep
        (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p))
          (Multiplicative (ZMod p)))
        (.ofAdd 1) Multiplicative.mem_zpowers_ofAdd_one d.1 := (rfl)

/-- Concrete non-vacuity witness: the regular representation of `Multiplicative (ZMod p)` over
`ZMod p` is not irreducible. -/
theorem not_isIrreducible_ofMulAction_zmod_prime :
    ¬ (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p))
      (Multiplicative (ZMod p))).IsIrreducible :=
  not_isIrreducible_ofMulAction_of_one_le (K := ZMod p) (p := p) (r := 1)
    Multiplicative.mem_zpowers_ofAdd_one (by simp) le_rfl

/-- Concrete non-vacuity witness: the regular representation of `Multiplicative (ZMod p)` over
`ZMod p` is indecomposable. -/
theorem not_exists_isCompl_subrepresentation_ofMulAction_zmod_prime :
    ¬ ∃ U W : Subrepresentation (Representation.ofMulAction (ZMod p) (Multiplicative (ZMod p))
        (Multiplicative (ZMod p))), U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W :=
  not_exists_isCompl_subrepresentation_ofMulAction (K := ZMod p) (p := p) (r := 1)
    Multiplicative.mem_zpowers_ofAdd_one (by simp)

end ZModPrimeWitness

end Representation

end PaperLib
