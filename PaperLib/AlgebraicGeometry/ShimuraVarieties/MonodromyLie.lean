module

public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.Group.Basic

import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Open-Subgroup Conjugation Normalizers, Character Weight Spaces, and Graded Lie Algebras

This module develops reusable algebraic and topological Lie-group infrastructure for monodromy
Lie algebras normalized by arithmetic groups and character-graded cocharacter filtrations:

1. **Open-subgroup conjugation normalizers** (`Subgroup`, `LieSubalgebra`): the conjugated
   intersection `Subgroup.conjInter U γ = U ⊓ U.comap (MulAut.conj γ).toMonoidHom`, topological
   openness in `U ⊓ P`, the adjoint Lie normalizer `LieSubalgebra.adNormalizer 𝔪 Ad`, and the
   open-subgroup Lie functoriality theorem `LieSubalgebra.le_adNormalizer_of_isOpen` proving that
   if `lieOf` is monotone, `Ad`-equivariant, and invariant under open restriction inside `U ⊓ P`,
   then `P ≤ (lieOf (U ⊓ P)).adNormalizer Ad`.
2. **Character weight spaces and `T`-invariant subquotients** (`Module`): `Module.charWeightSpace`
   over commutative semirings and monoids, unconditional `iSupIndep_charWeightSpace` over any
   field `k`, exact decomposition `W = ⨆ χ ∈ Φ, (W ⊓ Module.charWeightSpace ρ χ)` for
   `T`-invariant subspaces, and absence of nonzero `T`-fixed vectors in any subquotient
   `W₁ ⧸ W₂.submoduleOf W₁` when `1 ∉ Φ`.
3. **Cocharacter-graded Lie subalgebras** (`LieSubalgebra`): bracket multiplicativity on
   character weight spaces, the parabolic (`0 ≤ (μ χ).toAdd`), Levi (`(μ χ).toAdd = 0`), and
   unipotent (`0 < (μ χ).toAdd`) Lie subalgebras for a spanning weight set `Φ` and cocharacter
   pairing `μ : (T →* kˣ) →* Multiplicative ℤ`, absence of nonzero `T`-trivial subquotients on the
   unipotent Lie subalgebra, minuscule abelianity when `|(μ χ).toAdd| ≤ 1`, and dimension
   additivity over finite-dimensional Lie algebras.
4. **Concrete `[Nontrivial]` and sharpness witnesses** (`Matrix`): the `ℚˣ`-conjugation action on
   `Matrix (Fin 2) (Fin 2) ℚ` with weights `{id, 1, inv}` and `2`-adic cocharacter pairing
   `padicValRat 2 (χ 2)`, witnessing nontrivial abelian `1`-dimensional unipotent subalgebra with
   zero `ℚˣ`-trivial subquotients, contrasted with nonzero fixed vectors in the Levi subalgebra
   (`1 ∈ Φ`) and non-abelianity of the parabolic subalgebra.

## Main declarations

* `Subgroup.conjInter`, `Subgroup.mem_conjInter_iff`, `Subgroup.map_conj_conjInter`,
  `Subgroup.isOpen_conjInter`, `Subgroup.map_conj_inf_conjInter_le`,
  `Subgroup.isOpen_subgroupOf_conjInter`.
* `LieSubalgebra.adNormalizer`, `LieSubalgebra.mem_adNormalizer_iff`,
  `LieSubalgebra.mem_adNormalizer_iff_le`, `LieSubalgebra.le_adNormalizer_of_isOpen`.
* `Module.charWeightSpace`, `Module.mem_charWeightSpace_iff`, `Module.iSupIndep_charWeightSpace`,
  `Module.eq_biSup_inf_charWeightSpace_of_invariant`,
  `Module.forall_sub_mem_charWeightSpace_iff`, `Module.subquotientRep`,
  `Module.eq_zero_of_forall_subquotientRep_eq_self`.
* `LieEquiv.toEndHom`, `LieSubalgebra.bracket_mem_charWeightSpace`,
  `LieSubalgebra.cocharGradedLieSubalgebra`, `LieSubalgebra.cocharParabolicLieSubalgebra`,
  `LieSubalgebra.cocharLeviLieSubalgebra`, `LieSubalgebra.cocharUnipotentLieSubalgebra`,
  `LieSubalgebra.smul_mem_cocharUnipotentLieSubalgebra`,
  `LieSubalgebra.eq_zero_of_forall_subquotientRep_eq_self_unipotent`,
  `LieSubalgebra.isLieAbelian_cocharUnipotentLieSubalgebra`,
  `LieSubalgebra.finrank_cocharUnipotentLieSubalgebra`.
* `Matrix.gl2Ad`, `Matrix.gl2CocharPairing`, `Matrix.nontrivial_gl2CocharUnipotent`,
  `Matrix.isLieAbelian_gl2CocharUnipotent`, `Matrix.finrank_gl2CocharUnipotent`,
  `Matrix.eq_zero_of_forall_gl2Ad_eq_self_mem_gl2CocharUnipotent`,
  `Matrix.exists_nonzero_fixed_gl2CocharLevi`, `Matrix.not_isLieAbelian_gl2CocharParabolic`.
-/

@[expose] public section

/-! ### 1. Open-Subgroup Conjugation Normalizer Calculus -/

namespace Subgroup

section GroupConjInter

variable {G : Type*} [Group G]

/-- The conjugated intersection `U ∩ γ⁻¹ U γ` of a subgroup `U` with its preimage under
conjugation `g ↦ γ * g * γ⁻¹`. -/
def conjInter (U : Subgroup G) (γ : G) : Subgroup G :=
  U ⊓ U.comap (MulAut.conj γ).toMonoidHom

/-- Definitional formula for `Subgroup.conjInter`. -/
theorem conjInter_def (U : Subgroup G) (γ : G) :
    U.conjInter γ = U ⊓ U.comap (MulAut.conj γ).toMonoidHom :=
  rfl

/-- Membership criterion for `Subgroup.conjInter U γ`. -/
@[simp, grind =]
theorem mem_conjInter_iff (U : Subgroup G) (γ g : G) :
    g ∈ U.conjInter γ ↔ g ∈ U ∧ γ * g * γ⁻¹ ∈ U := by
  rw [conjInter_def, mem_inf, mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- `U.conjInter γ` is contained in `U`. -/
theorem conjInter_le (U : Subgroup G) (γ : G) : U.conjInter γ ≤ U :=
  inf_le_left

/-- Conjugation by `γ` maps `U.conjInter γ` onto `U.conjInter γ⁻¹`. -/
theorem map_conj_conjInter (U : Subgroup G) (γ : G) :
    (U.conjInter γ).map (MulAut.conj γ).toMonoidHom = U.conjInter γ⁻¹ := by
  ext x
  simp only [mem_map, mem_conjInter_iff, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨g, ⟨hgU, hconj⟩, rfl⟩
    refine ⟨hconj, ?_⟩
    simpa [mul_assoc] using hgU
  · rintro ⟨hxU, hconj⟩
    refine ⟨γ⁻¹ * x * γ, ⟨hconj, ?_⟩, ?_⟩
    · simpa [mul_assoc] using hxU
    · simp [mul_assoc]

/-- Conjugation by `γ` maps `U.conjInter γ` into `U`. -/
theorem map_conj_conjInter_le (U : Subgroup G) (γ : G) :
    (U.conjInter γ).map (MulAut.conj γ).toMonoidHom ≤ U := by
  rw [map_conj_conjInter]
  exact conjInter_le U γ⁻¹

/-- Intersecting `U ⊓ P` with `U.conjInter γ` equals `P ⊓ U.conjInter γ`. -/
theorem inf_conjInter_eq (U P : Subgroup G) (γ : G) :
    (U ⊓ P) ⊓ U.conjInter γ = P ⊓ U.conjInter γ := by
  ext g
  simp only [mem_inf, mem_conjInter_iff]
  tauto

/-- For any `γ ∈ P`, conjugation by `γ` maps `(U ⊓ P) ⊓ U.conjInter γ` into `U ⊓ P`. -/
theorem map_conj_inf_conjInter_le (U P : Subgroup G) {γ : G} (hγ : γ ∈ P) :
    ((U ⊓ P) ⊓ U.conjInter γ).map (MulAut.conj γ).toMonoidHom ≤ U ⊓ P := by
  rintro x ⟨g, ⟨⟨_, hgP⟩, hgConj⟩, rfl⟩
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨((mem_conjInter_iff U γ g).mp hgConj).2, P.mul_mem (P.mul_mem hγ hgP) (P.inv_mem hγ)⟩

end GroupConjInter

section TopologicalConjInter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group, `U.conjInter γ` is open whenever `U` is open. -/
theorem isOpen_conjInter {U : Subgroup G} (hU : IsOpen (U : Set G)) (γ : G) :
    IsOpen (U.conjInter γ : Set G) := by
  have hcoe : (U.conjInter γ : Set G) = (U : Set G) ∩ ((MulAut.conj γ) ⁻¹' (U : Set G)) := by
    ext g
    simp [MulAut.conj_apply]
  rw [hcoe]
  exact hU.inter (hU.preimage (IsTopologicalGroup.continuous_conj γ))

/-- Inside any subgroup `M`, `M ⊓ U.conjInter γ` is an open subgroup of `M` when `U` is open. -/
theorem isOpen_subgroupOf_conjInter {U : Subgroup G} (M : Subgroup G)
    (hU : IsOpen (U : Set G)) (γ : G) :
    IsOpen ((M ⊓ U.conjInter γ).subgroupOf M : Set M) := by
  have hpre : ((M ⊓ U.conjInter γ).subgroupOf M : Set M) =
      Subtype.val ⁻¹' (U.conjInter γ : Set G) := by
    ext ⟨x, hx⟩
    simp [Subgroup.mem_subgroupOf]
  rw [hpre]
  exact (isOpen_conjInter hU γ).preimage continuous_subtype_val

end TopologicalConjInter

end Subgroup

namespace LieSubalgebra

section AdNormalizer

variable {G R L : Type*} [Group G] [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma map_comp_lieHom {L₁ L₂ L₃ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [LieRing L₃] [LieAlgebra R L₃]
    (K : LieSubalgebra R L₁) (f : L₁ →ₗ⁅R⁆ L₂) (g : L₂ →ₗ⁅R⁆ L₃) :
    (K.map f).map g = K.map (g.comp f) := by
  rw [← LieSubalgebra.toSubmodule_inj]
  exact (Submodule.map_comp f.toLinearMap g.toLinearMap K.toSubmodule).symm

private lemma map_mono_lieHom {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {K₁ K₂ : LieSubalgebra R L₁} (f : L₁ →ₗ⁅R⁆ L₂)
    (h : K₁ ≤ K₂) : K₁.map f ≤ K₂.map f :=
  Submodule.map_mono ((LieSubalgebra.toSubmodule_le_toSubmodule K₁ K₂).mpr h)

/-- The subgroup of `G` normalizing a Lie subalgebra `𝔪` under a Lie automorphism action
`Ad : G →* (L ≃ₗ⁅R⁆ L)`. -/
def adNormalizer (𝔪 : LieSubalgebra R L) (Ad : G →* (L ≃ₗ⁅R⁆ L)) : Subgroup G where
  carrier := {g : G | 𝔪.map (Ad g).toLieHom = 𝔪}
  one_mem' := by
    change 𝔪.map (Ad 1).toLieHom = 𝔪
    rw [map_one]
    ext x
    simp
  mul_mem' {g h} hg hh := by
    change 𝔪.map (Ad (g * h)).toLieHom = 𝔪
    have hcomp : (Ad (g * h)).toLieHom = (Ad g).toLieHom.comp (Ad h).toLieHom := by
      ext x
      simp [map_mul]
    rw [hcomp, ← map_comp_lieHom]
    change (𝔪.map (Ad h).toLieHom).map (Ad g).toLieHom = 𝔪
    rw [hh, hg]
  inv_mem' {g} hg := by
    change 𝔪.map (Ad g⁻¹).toLieHom = 𝔪
    have hcomp : (Ad g⁻¹).toLieHom.comp (Ad g).toLieHom = LieHom.id := by
      ext x
      simp
    calc
      𝔪.map (Ad g⁻¹).toLieHom = (𝔪.map (Ad g).toLieHom).map (Ad g⁻¹).toLieHom := by
        rw [hg]
      _ = 𝔪.map ((Ad g⁻¹).toLieHom.comp (Ad g).toLieHom) := map_comp_lieHom 𝔪 _ _
      _ = 𝔪.map LieHom.id := by rw [hcomp]
      _ = 𝔪 := by ext x; simp

/-- Definitional carrier of `LieSubalgebra.adNormalizer`. -/
theorem adNormalizer_def (𝔪 : LieSubalgebra R L) (Ad : G →* (L ≃ₗ⁅R⁆ L)) :
    (𝔪.adNormalizer Ad : Set G) = {g : G | 𝔪.map (Ad g).toLieHom = 𝔪} :=
  rfl

/-- Membership criterion for `LieSubalgebra.adNormalizer`. -/
@[simp, grind =]
theorem mem_adNormalizer_iff (𝔪 : LieSubalgebra R L) (Ad : G →* (L ≃ₗ⁅R⁆ L)) (g : G) :
    g ∈ 𝔪.adNormalizer Ad ↔ 𝔪.map (Ad g).toLieHom = 𝔪 :=
  Iff.rfl

/-- Equivalence between `g ∈ 𝔪.adNormalizer Ad` and mutual inclusions under `Ad g` and
`Ad g⁻¹`. -/
theorem mem_adNormalizer_iff_le (𝔪 : LieSubalgebra R L) (Ad : G →* (L ≃ₗ⁅R⁆ L)) (g : G) :
    g ∈ 𝔪.adNormalizer Ad ↔ 𝔪.map (Ad g).toLieHom ≤ 𝔪 ∧ 𝔪.map (Ad g⁻¹).toLieHom ≤ 𝔪 := by
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · rw [(mem_adNormalizer_iff 𝔪 Ad g).mp hg]
    · rw [(mem_adNormalizer_iff 𝔪 Ad g⁻¹).mp ((𝔪.adNormalizer Ad).inv_mem hg)]
  · rintro ⟨hle, hinv⟩
    rw [mem_adNormalizer_iff]
    refine le_antisymm hle ?_
    have hcomp : (Ad g).toLieHom.comp (Ad g⁻¹).toLieHom = LieHom.id := by
      ext x
      simp
    have hid : 𝔪.map (LieHom.id : L →ₗ⁅R⁆ L) = 𝔪 := by
      ext x
      simp
    have hmap : (𝔪.map (Ad g⁻¹).toLieHom).map (Ad g).toLieHom ≤ 𝔪.map (Ad g).toLieHom :=
      map_mono_lieHom (Ad g).toLieHom hinv
    rw [map_comp_lieHom, hcomp, hid] at hmap
    exact hmap

/-- **Open-subgroup Lie normalizer theorem**: if `U` is an open subgroup of a topological group
`G`, `P ≤ G`, and `lieOf : Subgroup G → LieSubalgebra R L` is monotone, `Ad`-equivariant under
conjugation, and invariant under passing to open subgroups of `M = U ⊓ P`, then `P` normalizes
`lieOf (U ⊓ P)` under `Ad`. -/
theorem le_adNormalizer_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G]
    {U P : Subgroup G} (hU : IsOpen (U : Set G)) (Ad : G →* (L ≃ₗ⁅R⁆ L))
    (lieOf : Subgroup G → LieSubalgebra R L) (hmono : Monotone lieOf)
    (hequiv : ∀ g : G, ∀ H : Subgroup G,
      lieOf (H.map (MulAut.conj g).toMonoidHom) = (lieOf H).map (Ad g).toLieHom)
    (hopen : ∀ H ≤ U ⊓ P, IsOpen (H.subgroupOf (U ⊓ P) : Set ↥(U ⊓ P)) →
      lieOf H = lieOf (U ⊓ P)) :
    P ≤ (lieOf (U ⊓ P)).adNormalizer Ad := by
  have hstep : ∀ g ∈ P, (lieOf (U ⊓ P)).map (Ad g).toLieHom ≤ lieOf (U ⊓ P) := by
    intro g hg
    let H := (U ⊓ P) ⊓ U.conjInter g
    have hHM : H ≤ U ⊓ P := inf_le_left
    have hHopen : IsOpen (H.subgroupOf (U ⊓ P) : Set ↥(U ⊓ P)) :=
      Subgroup.isOpen_subgroupOf_conjInter (U ⊓ P) hU g
    calc
      (lieOf (U ⊓ P)).map (Ad g).toLieHom = (lieOf H).map (Ad g).toLieHom := by
        rw [hopen H hHM hHopen]
      _ = lieOf (H.map (MulAut.conj g).toMonoidHom) := (hequiv g H).symm
      _ ≤ lieOf (U ⊓ P) := hmono (Subgroup.map_conj_inf_conjInter_le U P hg)
  intro γ hγ
  rw [mem_adNormalizer_iff_le]
  exact ⟨hstep γ hγ, hstep γ⁻¹ (P.inv_mem hγ)⟩

end AdNormalizer

end LieSubalgebra

/-! ### 2. Character Weight Spaces, Invariant Subspace Decomposition, and Subquotients -/

namespace Module

section CharWeightSpace

variable {R T V : Type*} [CommSemiring R] [Monoid T] [AddCommMonoid V] [Module R V]

/-- The `χ`-weight subspace `{v : V | ∀ t : T, ρ t v = (χ t : R) • v}` for a monoid
representation `ρ : T →* (V →ₗ[R] V)` and a multiplicative character `χ : T →* Rˣ`. -/
def charWeightSpace (ρ : T →* (V →ₗ[R] V)) (χ : T →* Rˣ) : Submodule R V where
  carrier := {v : V | ∀ t : T, ρ t v = (χ t : R) • v}
  add_mem' {u v} hu hv t := by rw [map_add, hu t, hv t, smul_add]
  zero_mem' t := by simp
  smul_mem' c {v} hv t := by rw [map_smul, hv t, smul_comm]

/-- Underlying set of `Module.charWeightSpace ρ χ`. -/
theorem charWeightSpace_def (ρ : T →* (V →ₗ[R] V)) (χ : T →* Rˣ) :
    (charWeightSpace ρ χ : Set V) = {v : V | ∀ t : T, ρ t v = (χ t : R) • v} :=
  rfl

/-- Membership criterion for `Module.charWeightSpace ρ χ`. -/
@[simp, grind =]
theorem mem_charWeightSpace_iff (ρ : T →* (V →ₗ[R] V)) (χ : T →* Rˣ) (v : V) :
    v ∈ charWeightSpace ρ χ ↔ ∀ t : T, ρ t v = (χ t : R) • v :=
  Iff.rfl

/-- Every character weight space `charWeightSpace ρ χ` is `T`-invariant under `ρ`. -/
theorem smul_mem_charWeightSpace (ρ : T →* (V →ₗ[R] V)) (χ : T →* Rˣ) (t : T)
    {v : V} (hv : v ∈ charWeightSpace ρ χ) : ρ t v ∈ charWeightSpace ρ χ := by
  intro s
  calc
    ρ s (ρ t v) = (ρ s * ρ t) v := rfl
    _ = ρ (s * t) v := by rw [← map_mul]
    _ = (χ (s * t) : R) • v := hv (s * t)
    _ = ((χ s : R) * (χ t : R)) • v := by rw [map_mul, Units.val_mul]
    _ = (χ s : R) • ((χ t : R) • v) := mul_smul _ _ _
    _ = (χ s : R) • ρ t v := by rw [hv t]

end CharWeightSpace

section FieldIndependence

variable {k T V : Type*} [Field k] [Monoid T] [AddCommGroup V] [Module k V]

private theorem charWeightSpace_induction_step (ρ : T →* (V →ₗ[k] V))
    (W : Submodule k V) (hW : ∀ t : T, ∀ w ∈ W, ρ t w ∈ W) :
    ∀ (n : ℕ) (S : Finset (T →* kˣ)), S.card = n →
      ∀ (v : (T →* kˣ) → V), (∀ χ ∈ S, v χ ∈ charWeightSpace ρ χ) →
      (∑ χ ∈ S, v χ) ∈ W → ∀ χ ∈ S, v χ ∈ W := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard v hv hsum χ₁ hχ₁
    classical
    by_cases hS : (S.erase χ₁).Nonempty
    · obtain ⟨χ₂, hχ₂_erase⟩ := hS
      have hχ₂ : χ₂ ∈ S := Finset.mem_of_mem_erase hχ₂_erase
      have hne : χ₂ ≠ χ₁ := Finset.ne_of_mem_erase hχ₂_erase
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp hne.symm
      have hdiff_ne : (χ₁ t : k) - (χ₂ t : k) ≠ 0 :=
        sub_ne_zero.mpr (Units.val_injective.ne ht)
      let w : (T →* kˣ) → V := fun χ ↦ ((χ t : k) - (χ₂ t : k)) • v χ
      have hw_mem : ∀ χ ∈ S.erase χ₂, w χ ∈ charWeightSpace ρ χ := fun χ hχ ↦
        (charWeightSpace ρ χ).smul_mem _ (hv χ (Finset.mem_of_mem_erase hχ))
      have hw_sum : (∑ χ ∈ S.erase χ₂, w χ) ∈ W := by
        have hdrop : ∑ χ ∈ S.erase χ₂, w χ = ∑ χ ∈ S, w χ := by
          rw [← Finset.add_sum_erase S w hχ₂]
          simp [w]
        have heq : ∑ χ ∈ S, w χ = ρ t (∑ χ ∈ S, v χ) - (χ₂ t : k) • ∑ χ ∈ S, v χ := by
          simp only [w, sub_smul, Finset.sum_sub_distrib, map_sum, Finset.smul_sum]
          congr 1
          exact Finset.sum_congr rfl fun χ hχ ↦ ((hv χ hχ) t).symm
        rw [hdrop, heq]
        exact W.sub_mem (hW t _ hsum) (W.smul_mem _ hsum)
      have hcard' : (S.erase χ₂).card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hχ₂
      have hw1 : w χ₁ ∈ W :=
        ih _ hcard' (S.erase χ₂) rfl w hw_mem hw_sum χ₁ (Finset.mem_erase.mpr ⟨hne.symm, hχ₁⟩)
      have hsmul : ((χ₁ t : k) - (χ₂ t : k))⁻¹ • w χ₁ ∈ W := W.smul_mem _ hw1
      simpa [w, smul_smul, inv_mul_cancel₀ hdiff_ne] using hsmul
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hsingle : S = {χ₁} := by
        ext χ
        simp only [Finset.mem_singleton]
        constructor
        · intro hχ
          by_contra hne
          have hmem : χ ∈ S.erase χ₁ := Finset.mem_erase.mpr ⟨hne, hχ⟩
          rw [hS] at hmem
          simp at hmem
        · rintro rfl
          exact hχ₁
      rw [hsingle, Finset.sum_singleton] at hsum
      exact hsum

/-- **Unconditional linear independence of character weight spaces** over any field `k` and any
monoid `T`. -/
theorem iSupIndep_charWeightSpace (ρ : T →* (V →ₗ[k] V)) : iSupIndep (charWeightSpace ρ) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum χ hχ
  have hmem := charWeightSpace_induction_step ρ ⊥ (fun _ _ hx ↦ by simp_all)
    S.card S rfl v hv (by simp [hsum]) χ hχ
  simpa using hmem

/-- If `x` lies both in `charWeightSpace ρ χ₀` and in `⨆ χ ∈ Φ, charWeightSpace ρ χ` with
`χ₀ ∉ Φ`, then `x = 0`. -/
theorem eq_zero_of_mem_charWeightSpace_of_mem_biSup (ρ : T →* (V →ₗ[k] V))
    {Φ : Finset (T →* kˣ)} {χ₀ : T →* kˣ} (hχ₀ : χ₀ ∉ Φ) {x : V}
    (hx₀ : x ∈ charWeightSpace ρ χ₀) (hxΦ : x ∈ ⨆ χ ∈ Φ, charWeightSpace ρ χ) : x = 0 := by
  have hle : (⨆ χ ∈ Φ, charWeightSpace ρ χ) ≤ ⨆ (χ : T →* kˣ) (_ : χ ≠ χ₀),
      charWeightSpace ρ χ :=
    iSup₂_le fun χ hχ ↦ le_iSup₂_of_le χ (fun h ↦ hχ₀ (h ▸ hχ)) le_rfl
  exact Disjoint.le_bot (iSupIndep_charWeightSpace ρ χ₀) ⟨hx₀, hle hxΦ⟩

/-- If `⨆ χ ∈ Φ, charWeightSpace ρ χ = ⊤`, then every character `χ₀ ∉ Φ` has trivial weight
space. -/
theorem charWeightSpace_eq_bot_of_notMem (ρ : T →* (V →ₗ[k] V)) {Φ : Finset (T →* kˣ)}
    (hspan : ⨆ χ ∈ Φ, charWeightSpace ρ χ = ⊤) {χ₀ : T →* kˣ} (hχ₀ : χ₀ ∉ Φ) :
    charWeightSpace ρ χ₀ = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hx ↦
    eq_zero_of_mem_charWeightSpace_of_mem_biSup ρ hχ₀ hx (hspan ▸ Submodule.mem_top)

/-- **Weight-space decomposition of `T`-invariant subspaces**: any `T`-invariant subspace `W`
contained in `⨆ χ ∈ Φ, charWeightSpace ρ χ` decomposes as `⨆ χ ∈ Φ, W ⊓ charWeightSpace ρ χ`. -/
theorem eq_biSup_inf_charWeightSpace_of_invariant (ρ : T →* (V →ₗ[k] V))
    {Φ : Finset (T →* kˣ)} {W : Submodule k V} (hinv : ∀ t : T, ∀ w ∈ W, ρ t w ∈ W)
    (hW : W ≤ ⨆ χ ∈ Φ, charWeightSpace ρ χ) :
    W = ⨆ χ ∈ Φ, W ⊓ charWeightSpace ρ χ := by
  classical
  refine le_antisymm (fun w hw ↦ ?_) (iSup₂_le fun _ _ ↦ inf_le_left)
  have hw' : w ∈ ⨆ χ : Φ, charWeightSpace ρ χ.1 := by
    simpa [iSup_subtype'] using hW hw
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ w).mp hw'
  let v : (T →* kˣ) → V := fun χ ↦ if h : χ ∈ Φ then c ⟨χ, h⟩ else 0
  have hv_mem : ∀ χ ∈ Φ, v χ ∈ charWeightSpace ρ χ := fun χ hχ ↦ by
    simpa [v, hχ] using hc ⟨χ, hχ⟩
  have hv_sum : ∑ χ ∈ Φ, v χ = w := by
    calc
      ∑ χ ∈ Φ, v χ = ∑ χ : Φ, c χ := by
        rw [← Finset.sum_coe_sort Φ v]
        exact Finset.sum_congr rfl fun χ _ ↦ by simp [v, χ.2]
      _ = ∑ χ ∈ c.support, c χ :=
        (Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ ↦
          Finsupp.notMem_support_iff.mp hχ).symm
      _ = w := hsum
  have hv_W : ∀ χ ∈ Φ, v χ ∈ W :=
    charWeightSpace_induction_step ρ W hinv Φ.card Φ rfl v hv_mem (hv_sum.symm ▸ hw)
  rw [← hv_sum]
  exact Submodule.sum_mem _ fun χ hχ ↦
    Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ ⟨hv_W χ hχ, hv_mem χ hχ⟩)

/-- **Zero `T`-trivial subquotient criterion**: if `1 ∉ Φ`, `W₂` is `T`-invariant, and
`x ∈ ⨆ χ ∈ Φ, charWeightSpace ρ χ`, then `ρ t x - x ∈ W₂` for all `t : T` iff `x ∈ W₂`. -/
theorem forall_sub_mem_charWeightSpace_iff (ρ : T →* (V →ₗ[k] V)) {Φ : Finset (T →* kˣ)}
    (h1 : (1 : T →* kˣ) ∉ Φ) {W₂ : Submodule k V} (hW₂ : ∀ t : T, ∀ w ∈ W₂, ρ t w ∈ W₂)
    {x : V} (hx : x ∈ ⨆ χ ∈ Φ, charWeightSpace ρ χ) :
    (∀ t : T, ρ t x - x ∈ W₂) ↔ x ∈ W₂ := by
  classical
  constructor
  · intro hfix
    have hx' : x ∈ ⨆ χ : Φ, charWeightSpace ρ χ.1 := by simpa [iSup_subtype'] using hx
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx'
    let v : (T →* kˣ) → V := fun χ ↦ if h : χ ∈ Φ then c ⟨χ, h⟩ else 0
    have hv_mem : ∀ χ ∈ Φ, v χ ∈ charWeightSpace ρ χ := fun χ hχ ↦ by
      simpa [v, hχ] using hc ⟨χ, hχ⟩
    have hv_sum : ∑ χ ∈ Φ, v χ = x := by
      calc
        ∑ χ ∈ Φ, v χ = ∑ χ : Φ, c χ := by
          rw [← Finset.sum_coe_sort Φ v]
          exact Finset.sum_congr rfl fun χ _ ↦ by simp [v, χ.2]
        _ = ∑ χ ∈ c.support, c χ :=
          (Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ ↦
            Finsupp.notMem_support_iff.mp hχ).symm
        _ = x := hsum
    have hcomp_W₂ : ∀ χ ∈ Φ, v χ ∈ W₂ := by
      intro χ hχ
      have hne1 : χ ≠ 1 := fun h ↦ h1 (h ▸ hχ)
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp hne1
      have hdiff_ne : (χ t : k) - 1 ≠ 0 := sub_ne_zero.mpr (Units.val_injective.ne ht)
      let w : (T →* kˣ) → V := fun ψ ↦ ((ψ t : k) - 1) • v ψ
      have hw_mem : ∀ ψ ∈ Φ, w ψ ∈ charWeightSpace ρ ψ := fun ψ hψ ↦
        (charWeightSpace ρ ψ).smul_mem _ (hv_mem ψ hψ)
      have hw_sum : (∑ ψ ∈ Φ, w ψ) ∈ W₂ := by
        have heq : ∑ ψ ∈ Φ, w ψ = ρ t x - x := by
          rw [← hv_sum]
          simp only [w, sub_smul, one_smul, Finset.sum_sub_distrib, map_sum]
          congr 1
          exact Finset.sum_congr rfl fun ψ hψ ↦ ((hv_mem ψ hψ) t).symm
        rw [heq]
        exact hfix t
      have hwχ : w χ ∈ W₂ :=
        charWeightSpace_induction_step ρ W₂ hW₂ Φ.card Φ rfl w hw_mem hw_sum χ hχ
      have hsmul : ((χ t : k) - 1)⁻¹ • w χ ∈ W₂ := W₂.smul_mem _ hwχ
      simpa [w, smul_smul, inv_mul_cancel₀ hdiff_ne] using hsmul
    rw [← hv_sum]
    exact Submodule.sum_mem _ hcomp_W₂
  · intro hxW₂ t
    exact W₂.sub_mem (hW₂ t x hxW₂) hxW₂

/-- Induced `T`-representation on a subquotient `W₁ ⧸ W₂.submoduleOf W₁` for `T`-invariant
submodules `W₁, W₂`. -/
def subquotientRep (ρ : T →* (V →ₗ[k] V)) {W₁ W₂ : Submodule k V}
    (hW₁ : ∀ t : T, ∀ x ∈ W₁, ρ t x ∈ W₁) (hW₂ : ∀ t : T, ∀ x ∈ W₂, ρ t x ∈ W₂) :
    T →* (W₁ ⧸ W₂.submoduleOf W₁ →ₗ[k] W₁ ⧸ W₂.submoduleOf W₁) where
  toFun t := Submodule.mapQ (W₂.submoduleOf W₁) (W₂.submoduleOf W₁)
    ((ρ t).restrict fun x hx ↦ hW₁ t x hx)
    (fun ⟨x, _⟩ hx ↦ hW₂ t x hx)
  map_one' := LinearMap.ext fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    apply congr_arg Submodule.Quotient.mk
    ext
    simp
  map_mul' s t := LinearMap.ext fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    apply congr_arg Submodule.Quotient.mk
    ext
    simp [mul_apply_eq_comp]

/-- Pointwise evaluation of `Module.subquotientRep` on quotient classes. -/
@[simp, grind =]
theorem subquotientRep_apply_mk (ρ : T →* (V →ₗ[k] V)) {W₁ W₂ : Submodule k V}
    (hW₁ : ∀ t : T, ∀ x ∈ W₁, ρ t x ∈ W₁) (hW₂ : ∀ t : T, ∀ x ∈ W₂, ρ t x ∈ W₂)
    (t : T) (x : W₁) :
    subquotientRep ρ hW₁ hW₂ t (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ρ t x.1, hW₁ t x.1 x.2⟩ :=
  rfl

/-- If `1 ∉ Φ` and `W₁ ≤ ⨆ χ ∈ Φ, charWeightSpace ρ χ`, then the subquotient
`W₁ ⧸ W₂.submoduleOf W₁` has zero nonzero `T`-fixed vectors. -/
theorem eq_zero_of_forall_subquotientRep_eq_self (ρ : T →* (V →ₗ[k] V))
    {Φ : Finset (T →* kˣ)} (h1 : (1 : T →* kˣ) ∉ Φ) {W₁ W₂ : Submodule k V}
    (hW₁_inv : ∀ t : T, ∀ x ∈ W₁, ρ t x ∈ W₁) (hW₂_inv : ∀ t : T, ∀ x ∈ W₂, ρ t x ∈ W₂)
    (hW₁ : W₁ ≤ ⨆ χ ∈ Φ, charWeightSpace ρ χ)
    {q : W₁ ⧸ W₂.submoduleOf W₁} (hq : ∀ t : T, subquotientRep ρ hW₁_inv hW₂_inv t q = q) :
    q = 0 := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero]
  change x ∈ W₂
  rw [← forall_sub_mem_charWeightSpace_iff ρ h1 hW₂_inv (hW₁ hx)]
  intro t
  have hqt := hq t
  rw [subquotientRep_apply_mk, Submodule.Quotient.eq] at hqt
  exact hqt

end FieldIndependence

end Module

/-! ### 3. Cocharacter-Graded Lie Algebras and Minuscule Abelianity -/

namespace LieEquiv

section ToEndHom

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The group homomorphism sending a Lie algebra automorphism `L ≃ₗ⁅R⁆ L` to its underlying
`R`-linear endomorphism in `Module.End R L`. -/
def toEndHom : (L ≃ₗ⁅R⁆ L) →* (L →ₗ[R] L) where
  toFun e := e.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `LieEquiv.toEndHom`. -/
@[simp, grind =]
theorem toEndHom_apply (e : L ≃ₗ⁅R⁆ L) (x : L) : toEndHom e x = e x :=
  rfl

end ToEndHom

end LieEquiv

namespace LieSubalgebra

section BracketWeight

variable {R T L : Type*} [CommRing R] [Monoid T] [LieRing L] [LieAlgebra R L]

/-- Lie bracket multiplicativity on character weight spaces: if `x` has weight `χ₁` and `y`
has weight `χ₂`, then `⁅x, y⁆` has weight `χ₁ * χ₂`. -/
theorem bracket_mem_charWeightSpace (Ad : T →* (L ≃ₗ⁅R⁆ L)) {χ₁ χ₂ : T →* Rˣ} {x y : L}
    (hx : x ∈ Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ₁)
    (hy : y ∈ Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ₂) :
    ⁅x, y⁆ ∈ Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) (χ₁ * χ₂) := by
  intro t
  have hx' : Ad t x = (χ₁ t : R) • x := hx t
  have hy' : Ad t y = (χ₂ t : R) • y := hy t
  calc
    (LieEquiv.toEndHom.comp Ad) t ⁅x, y⁆ = Ad t ⁅x, y⁆ := rfl
    _ = ⁅Ad t x, Ad t y⁆ := (Ad t).map_lie x y
    _ = ⁅(χ₁ t : R) • x, (χ₂ t : R) • y⁆ := by rw [hx', hy']
    _ = (χ₁ t : R) • ((χ₂ t : R) • ⁅x, y⁆) := by rw [smul_lie, lie_smul]
    _ = ((χ₁ * χ₂) t : R) • ⁅x, y⁆ := by rw [← mul_smul, MonoidHom.mul_apply, Units.val_mul]

end BracketWeight

section CocharGrading

variable {k T L : Type*} [Field k] [Monoid T] [LieRing L] [LieAlgebra k L]

/-- The Lie subalgebra of `L` spanned by weight spaces `χ ∈ Φ` satisfying an additively closed
integer predicate `P (μ χ).toAdd`, given `⨆ χ ∈ Φ, charWeightSpace _ χ = ⊤`. -/
def cocharGradedLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (P : ℤ → Prop)
    (hP : ∀ a b, P a → P b → P (a + b)) : LieSubalgebra k L where
  __ := ⨆ (χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ
  lie_mem' {x y} hx hy := by
    let Adₗ := LieEquiv.toEndHom.comp Ad
    let S : Submodule k L := ⨆ (χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace Adₗ χ
    change x ∈ S at hx
    change y ∈ S at hy
    change ⁅x, y⁆ ∈ S
    have hsub : ∀ χ₁ ∈ Φ, P (μ χ₁).toAdd → ∀ u ∈ Module.charWeightSpace Adₗ χ₁,
        ∀ χ₂ ∈ Φ, P (μ χ₂).toAdd → ∀ v ∈ Module.charWeightSpace Adₗ χ₂, ⁅u, v⁆ ∈ S := by
      intro χ₁ _ hμ₁ u hu χ₂ _ hμ₂ v hv
      have hbr : ⁅u, v⁆ ∈ Module.charWeightSpace Adₗ (χ₁ * χ₂) :=
        bracket_mem_charWeightSpace Ad hu hv
      classical
      by_cases hmem : χ₁ * χ₂ ∈ Φ
      · have hμ₁₂ : P (μ (χ₁ * χ₂)).toAdd := by
          rw [map_mul, toAdd_mul]
          exact hP _ _ hμ₁ hμ₂
        exact Submodule.mem_iSup_of_mem (χ₁ * χ₂)
          (Submodule.mem_iSup_of_mem hmem (Submodule.mem_iSup_of_mem hμ₁₂ hbr))
      · have hzero : ⁅u, v⁆ = 0 :=
          Module.eq_zero_of_mem_charWeightSpace_of_mem_biSup Adₗ hmem hbr
            (hspan ▸ Submodule.mem_top)
        rw [hzero]
        exact S.zero_mem
    refine Submodule.iSup_induction (p := fun χ ↦
        ⨆ (_ : χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace Adₗ χ)
      (motive := fun u ↦ ⁅u, y⁆ ∈ S) hx ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [add_lie]; exact S.add_mem ha hb)
    intro χ₁ u hx₁
    refine Submodule.iSup_induction (p := fun _ : χ₁ ∈ Φ ↦
        ⨆ (_ : P (μ χ₁).toAdd), Module.charWeightSpace Adₗ χ₁)
      (motive := fun u ↦ ⁅u, y⁆ ∈ S) hx₁ ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [add_lie]; exact S.add_mem ha hb)
    intro hmem₁ u hu₁
    refine Submodule.iSup_induction
      (p := fun _ : P (μ χ₁).toAdd ↦ Module.charWeightSpace Adₗ χ₁)
      (motive := fun u ↦ ⁅u, y⁆ ∈ S) hu₁ ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [add_lie]; exact S.add_mem ha hb)
    intro hμ₁ u hu
    refine Submodule.iSup_induction (p := fun χ ↦
        ⨆ (_ : χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace Adₗ χ)
      (motive := fun v ↦ ⁅u, v⁆ ∈ S) hy ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [lie_add]; exact S.add_mem ha hb)
    intro χ₂ v hy₂
    refine Submodule.iSup_induction (p := fun _ : χ₂ ∈ Φ ↦
        ⨆ (_ : P (μ χ₂).toAdd), Module.charWeightSpace Adₗ χ₂)
      (motive := fun v ↦ ⁅u, v⁆ ∈ S) hy₂ ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [lie_add]; exact S.add_mem ha hb)
    intro hmem₂ v hv₂
    refine Submodule.iSup_induction
      (p := fun _ : P (μ χ₂).toAdd ↦ Module.charWeightSpace Adₗ χ₂)
      (motive := fun v ↦ ⁅u, v⁆ ∈ S) hv₂ ?_ (by simp)
      (fun _ _ ha hb ↦ by rw [lie_add]; exact S.add_mem ha hb)
    intro hμ₂ v hv
    exact hsub χ₁ hmem₁ hμ₁ u hu χ₂ hmem₂ hμ₂ v hv

/-- Underlying submodule of `LieSubalgebra.cocharGradedLieSubalgebra`. -/
@[simp]
theorem cocharGradedLieSubalgebra_toSubmodule (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (P : ℤ → Prop)
    (hP : ∀ a b, P a → P b → P (a + b)) :
    (cocharGradedLieSubalgebra Ad Φ hspan μ P hP : Submodule k L) =
      ⨆ (χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ :=
  rfl

/-- Every cocharacter-graded Lie subalgebra is `T`-invariant under `Ad`. -/
theorem smul_mem_cocharGradedLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (P : ℤ → Prop)
    (hP : ∀ a b, P a → P b → P (a + b)) (t : T) {x : L}
    (hx : x ∈ cocharGradedLieSubalgebra Ad Φ hspan μ P hP) :
    Ad t x ∈ cocharGradedLieSubalgebra Ad Φ hspan μ P hP := by
  let Adₗ := LieEquiv.toEndHom.comp Ad
  let S : Submodule k L := ⨆ (χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace Adₗ χ
  change x ∈ S at hx
  change Adₗ t x ∈ S
  refine Submodule.iSup_induction (p := fun χ ↦
      ⨆ (_ : χ ∈ Φ) (_ : P (μ χ).toAdd), Module.charWeightSpace Adₗ χ)
    (motive := fun u ↦ Adₗ t u ∈ S) hx ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
  intro χ u hχ
  refine Submodule.iSup_induction (p := fun _ : χ ∈ Φ ↦
      ⨆ (_ : P (μ χ).toAdd), Module.charWeightSpace Adₗ χ)
    (motive := fun u ↦ Adₗ t u ∈ S) hχ ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
  intro hmem u hu₁
  refine Submodule.iSup_induction (p := fun _ : P (μ χ).toAdd ↦ Module.charWeightSpace Adₗ χ)
    (motive := fun u ↦ Adₗ t u ∈ S) hu₁ ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
  intro hμ u hu
  exact Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hmem
    (Submodule.mem_iSup_of_mem hμ (Module.smul_mem_charWeightSpace Adₗ χ t hu)))

/-- The **parabolic Lie subalgebra** associated to a cocharacter pairing `μ`, spanned by weight
spaces with `0 ≤ (μ χ).toAdd`. -/
def cocharParabolicLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) : LieSubalgebra k L :=
  cocharGradedLieSubalgebra Ad Φ hspan μ (fun n ↦ 0 ≤ n) (fun _ _ ↦ add_nonneg)

/-- The **Levi Lie subalgebra** associated to a cocharacter pairing `μ`, spanned by weight spaces
with `(μ χ).toAdd = 0`. -/
def cocharLeviLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) : LieSubalgebra k L :=
  cocharGradedLieSubalgebra Ad Φ hspan μ (fun n ↦ n = 0)
    (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])

/-- The **unipotent radical Lie subalgebra** associated to a cocharacter pairing `μ`, spanned by
weight spaces with `0 < (μ χ).toAdd`. -/
def cocharUnipotentLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) : LieSubalgebra k L :=
  cocharGradedLieSubalgebra Ad Φ hspan μ (fun n ↦ 0 < n) (fun _ _ ↦ add_pos)

/-- Underlying submodule of `cocharParabolicLieSubalgebra` as a filtered `iSup`. -/
theorem cocharParabolicLieSubalgebra_toSubmodule (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) :
    (cocharParabolicLieSubalgebra Ad Φ hspan μ : Submodule k L) =
      ⨆ χ ∈ Φ.filter (fun χ ↦ 0 ≤ (μ χ).toAdd),
        Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ := by
  rw [cocharParabolicLieSubalgebra, cocharGradedLieSubalgebra_toSubmodule]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun χ hχ ↦ iSup_le fun hμ ↦ ?_
    exact le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hχ, hμ⟩) le_rfl
  · refine iSup₂_le fun χ hχ ↦ ?_
    obtain ⟨hmem, hμ⟩ := Finset.mem_filter.mp hχ
    exact le_iSup₂_of_le χ hmem (le_iSup_of_le hμ le_rfl)

/-- Underlying submodule of `cocharLeviLieSubalgebra` as a filtered `iSup`. -/
theorem cocharLeviLieSubalgebra_toSubmodule (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) :
    (cocharLeviLieSubalgebra Ad Φ hspan μ : Submodule k L) =
      ⨆ χ ∈ Φ.filter (fun χ ↦ (μ χ).toAdd = 0),
        Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ := by
  rw [cocharLeviLieSubalgebra, cocharGradedLieSubalgebra_toSubmodule]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun χ hχ ↦ iSup_le fun hμ ↦ ?_
    exact le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hχ, hμ⟩) le_rfl
  · refine iSup₂_le fun χ hχ ↦ ?_
    obtain ⟨hmem, hμ⟩ := Finset.mem_filter.mp hχ
    exact le_iSup₂_of_le χ hmem (le_iSup_of_le hμ le_rfl)

/-- Underlying submodule of `cocharUnipotentLieSubalgebra` as a filtered `iSup`. -/
theorem cocharUnipotentLieSubalgebra_toSubmodule (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) :
    (cocharUnipotentLieSubalgebra Ad Φ hspan μ : Submodule k L) =
      ⨆ χ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd),
        Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ := by
  rw [cocharUnipotentLieSubalgebra, cocharGradedLieSubalgebra_toSubmodule]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun χ hχ ↦ iSup_le fun hμ ↦ ?_
    exact le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hχ, hμ⟩) le_rfl
  · refine iSup₂_le fun χ hχ ↦ ?_
    obtain ⟨hmem, hμ⟩ := Finset.mem_filter.mp hχ
    exact le_iSup₂_of_le χ hmem (le_iSup_of_le hμ le_rfl)

/-- The Levi subalgebra lies inside the parabolic subalgebra. -/
theorem cocharLeviLieSubalgebra_le_cocharParabolicLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) :
    cocharLeviLieSubalgebra Ad Φ hspan μ ≤ cocharParabolicLieSubalgebra Ad Φ hspan μ := by
  change (cocharLeviLieSubalgebra Ad Φ hspan μ : Submodule k L) ≤
    (cocharParabolicLieSubalgebra Ad Φ hspan μ : Submodule k L)
  rw [cocharLeviLieSubalgebra_toSubmodule, cocharParabolicLieSubalgebra_toSubmodule]
  exact iSup₂_le fun χ hχ ↦ by
    obtain ⟨hmem, hμ⟩ := Finset.mem_filter.mp hχ
    exact le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hmem, le_of_eq hμ.symm⟩) le_rfl

/-- The unipotent subalgebra lies inside the parabolic subalgebra. -/
theorem cocharUnipotentLieSubalgebra_le_cocharParabolicLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) :
    cocharUnipotentLieSubalgebra Ad Φ hspan μ ≤ cocharParabolicLieSubalgebra Ad Φ hspan μ := by
  change (cocharUnipotentLieSubalgebra Ad Φ hspan μ : Submodule k L) ≤
    (cocharParabolicLieSubalgebra Ad Φ hspan μ : Submodule k L)
  rw [cocharUnipotentLieSubalgebra_toSubmodule, cocharParabolicLieSubalgebra_toSubmodule]
  exact iSup₂_le fun χ hχ ↦ by
    obtain ⟨hmem, hμ⟩ := Finset.mem_filter.mp hχ
    exact le_iSup₂_of_le χ (Finset.mem_filter.mpr ⟨hmem, le_of_lt hμ⟩) le_rfl

/-- `cocharParabolicLieSubalgebra` is `T`-invariant under `Ad`. -/
theorem smul_mem_cocharParabolicLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (t : T) {x : L}
    (hx : x ∈ cocharParabolicLieSubalgebra Ad Φ hspan μ) :
    Ad t x ∈ cocharParabolicLieSubalgebra Ad Φ hspan μ :=
  smul_mem_cocharGradedLieSubalgebra Ad Φ hspan μ _ _ t hx

/-- `cocharLeviLieSubalgebra` is `T`-invariant under `Ad`. -/
theorem smul_mem_cocharLeviLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (t : T) {x : L}
    (hx : x ∈ cocharLeviLieSubalgebra Ad Φ hspan μ) :
    Ad t x ∈ cocharLeviLieSubalgebra Ad Φ hspan μ :=
  smul_mem_cocharGradedLieSubalgebra Ad Φ hspan μ _ _ t hx

/-- `cocharUnipotentLieSubalgebra` is `T`-invariant under `Ad`. -/
theorem smul_mem_cocharUnipotentLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (t : T) {x : L}
    (hx : x ∈ cocharUnipotentLieSubalgebra Ad Φ hspan μ) :
    Ad t x ∈ cocharUnipotentLieSubalgebra Ad Φ hspan μ :=
  smul_mem_cocharGradedLieSubalgebra Ad Φ hspan μ _ _ t hx

/-- **Zero `T`-trivial subquotients on the unipotent subalgebra**: any `T`-invariant subquotient
`W₁ ⧸ W₂.submoduleOf W₁` with `W₁ ≤ cocharUnipotentLieSubalgebra Ad Φ hspan μ` has zero nonzero
`T`-fixed vectors. -/
theorem eq_zero_of_forall_subquotientRep_eq_self_unipotent (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) {W₁ W₂ : Submodule k L}
    (hW₁_inv : ∀ t : T, ∀ x ∈ W₁, LieEquiv.toEndHom.comp Ad t x ∈ W₁)
    (hW₂_inv : ∀ t : T, ∀ x ∈ W₂, LieEquiv.toEndHom.comp Ad t x ∈ W₂)
    (hW₁ : W₁ ≤ (cocharUnipotentLieSubalgebra Ad Φ hspan μ : Submodule k L))
    {q : W₁ ⧸ W₂.submoduleOf W₁}
    (hq : ∀ t : T, Module.subquotientRep (LieEquiv.toEndHom.comp Ad) hW₁_inv hW₂_inv t q = q) :
    q = 0 := by
  have h1 : (1 : T →* kˣ) ∉ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd) := by
    simp [map_one]
  rw [cocharUnipotentLieSubalgebra_toSubmodule] at hW₁
  exact Module.eq_zero_of_forall_subquotientRep_eq_self (LieEquiv.toEndHom.comp Ad)
    h1 hW₁_inv hW₂_inv hW₁ hq

/-- **Minuscule abelianity**: if every weight `χ ∈ Φ` satisfies `|(μ χ).toAdd| ≤ 1`, then the
unipotent Lie subalgebra `cocharUnipotentLieSubalgebra Ad Φ hspan μ` is abelian. -/
theorem isLieAbelian_cocharUnipotentLieSubalgebra (Ad : T →* (L ≃ₗ⁅k⁆ L))
    (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) (hmin : ∀ χ ∈ Φ, |(μ χ).toAdd| ≤ 1) :
    IsLieAbelian (cocharUnipotentLieSubalgebra Ad Φ hspan μ) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  let Adₗ := LieEquiv.toEndHom.comp Ad
  have hx : x.1 ∈ ⨆ χ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd), Module.charWeightSpace Adₗ χ := by
    rw [← cocharUnipotentLieSubalgebra_toSubmodule]; exact x.2
  have hy : y.1 ∈ ⨆ χ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd), Module.charWeightSpace Adₗ χ := by
    rw [← cocharUnipotentLieSubalgebra_toSubmodule]; exact y.2
  change ⁅x.1, y.1⁆ = 0
  have hpiece : ∀ χ₁ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd),
      ∀ u ∈ Module.charWeightSpace Adₗ χ₁,
      ∀ χ₂ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd),
      ∀ v ∈ Module.charWeightSpace Adₗ χ₂, ⁅u, v⁆ = 0 := by
    intro χ₁ hχ₁ u hu χ₂ hχ₂ v hv
    obtain ⟨hmem₁, hpos₁⟩ := Finset.mem_filter.mp hχ₁
    obtain ⟨hmem₂, hpos₂⟩ := Finset.mem_filter.mp hχ₂
    have hnot : χ₁ * χ₂ ∉ Φ := by
      intro hmem₁₂
      have hle := (abs_le.mp (hmin _ hmem₁₂)).2
      rw [map_mul, toAdd_mul] at hle
      omega
    exact Module.eq_zero_of_mem_charWeightSpace_of_mem_biSup Adₗ hnot
      (bracket_mem_charWeightSpace Ad hu hv) (hspan ▸ Submodule.mem_top)
  refine Submodule.iSup_induction (p := fun χ ↦
      ⨆ (_ : χ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd)), Module.charWeightSpace Adₗ χ)
    (motive := fun u ↦ ⁅u, y.1⁆ = 0) hx ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
  intro χ₁ u hx₁
  refine Submodule.iSup_induction (p := fun _ : χ₁ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd) ↦
      Module.charWeightSpace Adₗ χ₁)
    (motive := fun u ↦ ⁅u, y.1⁆ = 0) hx₁ ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
  intro hχ₁ u hu
  refine Submodule.iSup_induction (p := fun χ ↦
      ⨆ (_ : χ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd)), Module.charWeightSpace Adₗ χ)
    (motive := fun v ↦ ⁅u, v⁆ = 0) hy ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
  intro χ₂ v hy₂
  refine Submodule.iSup_induction (p := fun _ : χ₂ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd) ↦
      Module.charWeightSpace Adₗ χ₂)
    (motive := fun v ↦ ⁅u, v⁆ = 0) hy₂ ?_ (by simp)
    (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
  intro hχ₂ v hv
  exact hpiece χ₁ hχ₁ u hu χ₂ hχ₂ v hv

/-- **Dimension additivity**: over a finite-dimensional Lie algebra `L`, the dimension of
`cocharUnipotentLieSubalgebra` equals the sum of the dimensions of its positive-weight spaces. -/
theorem finrank_cocharUnipotentLieSubalgebra [FiniteDimensional k L]
    (Ad : T →* (L ≃ₗ⁅k⁆ L)) (Φ : Finset (T →* kˣ))
    (hspan : ⨆ χ ∈ Φ, Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ = ⊤)
    (μ : (T →* kˣ) →* Multiplicative ℤ) :
    Module.finrank k (cocharUnipotentLieSubalgebra Ad Φ hspan μ) =
      ∑ χ ∈ Φ.filter (fun χ ↦ 0 < (μ χ).toAdd),
        Module.finrank k (Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ) := by
  let S := Φ.filter (fun χ ↦ 0 < (μ χ).toAdd)
  let V : S → Submodule k L := fun χ ↦ Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ.1
  have hind : iSupIndep V :=
    (Module.iSupIndep_charWeightSpace (LieEquiv.toEndHom.comp Ad)).comp Subtype.coe_injective
  have heq : (cocharUnipotentLieSubalgebra Ad Φ hspan μ : Submodule k L) = ⨆ χ : S, V χ := by
    rw [cocharUnipotentLieSubalgebra_toSubmodule, iSup_subtype']
  have hfin : Module.finrank k (cocharUnipotentLieSubalgebra Ad Φ hspan μ) =
      Module.finrank k ↥(⨆ χ : S, V χ) := by
    let e : (cocharUnipotentLieSubalgebra Ad Φ hspan μ : Submodule k L) ≃ₗ[k]
        ↥(⨆ χ : S, V χ) :=
      LinearEquiv.ofEq (cocharUnipotentLieSubalgebra Ad Φ hspan μ : Submodule k L)
        (⨆ χ : S, V χ) heq
    exact e.finrank_eq
  rw [hfin, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind]
  exact Finset.sum_coe_sort S fun χ ↦
    Module.finrank k ↥(Module.charWeightSpace (LieEquiv.toEndHom.comp Ad) χ)

end CocharGrading

end LieSubalgebra

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses on `gl₂(ℚ)` -/

namespace Matrix

section Gl2Witness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Diagonal invertible matrix `diag(t, 1)` in `M₂(ℚ)`. -/
def gl2DiagUnit (t : ℚˣ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.diagonal fun i ↦ if i = 0 then (t : ℚ) else 1

/-- Invertibility witness for `Matrix.gl2DiagUnit t`. -/
@[instance_reducible]
def invertibleGl2DiagUnit (t : ℚˣ) : Invertible (gl2DiagUnit t) where
  invOf := gl2DiagUnit t⁻¹
  invOf_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gl2DiagUnit, Matrix.mul_apply]
  mul_invOf_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gl2DiagUnit, Matrix.mul_apply]

private lemma gl2DiagUnit_one : gl2DiagUnit (1 : ℚˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2DiagUnit]

private lemma gl2DiagUnit_mul (s t : ℚˣ) :
    gl2DiagUnit (s * t) = gl2DiagUnit s * gl2DiagUnit t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2DiagUnit, Matrix.mul_apply]

private lemma gl2DiagUnit_mul_inv (t : ℚˣ) : gl2DiagUnit t * gl2DiagUnit t⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2DiagUnit, Matrix.mul_apply]

/-- Adjoint conjugation action of `ℚˣ` on `M₂(ℚ)` via `X ↦ diag(t, 1) * X * diag(t⁻¹, 1)`. -/
def gl2Ad : ℚˣ →* (Matrix (Fin 2) (Fin 2) ℚ ≃ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ) where
  toFun t := Matrix.lieConj (gl2DiagUnit t) (invertibleGl2DiagUnit t)
  map_one' := LieEquiv.ext fun X ↦ by
    simp only [Matrix.lieConj_apply, gl2DiagUnit_one, inv_one, Matrix.one_mul, Matrix.mul_one,
      one_apply_eq_self]
  map_mul' s t := LieEquiv.ext fun X ↦ by
    simp only [mul_apply_eq_comp, Matrix.lieConj_apply]
    have h1 : (gl2DiagUnit t)⁻¹ = gl2DiagUnit t⁻¹ :=
      Matrix.inv_eq_right_inv (gl2DiagUnit_mul_inv t)
    have h2 : (gl2DiagUnit s)⁻¹ = gl2DiagUnit s⁻¹ :=
      Matrix.inv_eq_right_inv (gl2DiagUnit_mul_inv s)
    have h12 : (gl2DiagUnit (s * t))⁻¹ = gl2DiagUnit (s * t)⁻¹ :=
      Matrix.inv_eq_right_inv (gl2DiagUnit_mul_inv (s * t))
    rw [h1, h2, h12, gl2DiagUnit_mul, mul_inv, mul_comm s⁻¹ t⁻¹, gl2DiagUnit_mul t⁻¹ s⁻¹]
    simp only [Matrix.mul_assoc]

/-- Evaluation of `Matrix.gl2Ad t X` at matrix entries. -/
@[simp]
theorem gl2Ad_apply_entry (t : ℚˣ) (X : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    gl2Ad t X i j =
      (if i = 0 then (t : ℚ) else 1) * X i j * (if j = 0 then ((t⁻¹ : ℚˣ) : ℚ) else 1) := by
  have hconj : gl2Ad t X = gl2DiagUnit t * X * (gl2DiagUnit t)⁻¹ := Matrix.lieConj_apply _ _ _
  rw [hconj, Matrix.inv_eq_right_inv (gl2DiagUnit_mul_inv t)]
  fin_cases i <;> fin_cases j <;> simp [gl2DiagUnit, Matrix.mul_apply, mul_assoc]

/-- Positive character `t ↦ t` on `ℚˣ`. -/
def gl2ChiPos : ℚˣ →* ℚˣ := MonoidHom.id ℚˣ

/-- Negative character `t ↦ t⁻¹` on `ℚˣ`. -/
def gl2ChiNeg : ℚˣ →* ℚˣ where
  toFun t := t⁻¹
  map_one' := inv_one
  map_mul' s t := by rw [mul_inv, mul_comm]

private lemma gl2Chi_pairwise_ne :
    gl2ChiPos ≠ (1 : ℚˣ →* ℚˣ) ∧ gl2ChiPos ≠ gl2ChiNeg ∧ (1 : ℚˣ →* ℚˣ) ≠ gl2ChiNeg := by
  let two : ℚˣ := Units.mk0 2 (by norm_num)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congr_arg Units.val (DFunLike.congr_fun h two)
    norm_num [two, gl2ChiPos] at h2
  · have h2 := congr_arg Units.val (DFunLike.congr_fun h two)
    norm_num [two, gl2ChiPos, gl2ChiNeg] at h2
  · have h2 := congr_arg Units.val (DFunLike.congr_fun h two)
    norm_num [two, gl2ChiNeg] at h2

/-- Weight set `{gl2ChiPos, 1, gl2ChiNeg}` for the `ℚˣ`-adjoint action on `M₂(ℚ)`. -/
def gl2WeightSet : Finset (ℚˣ →* ℚˣ) where
  val := ↑[gl2ChiPos, (1 : ℚˣ →* ℚˣ), gl2ChiNeg]
  nodup := by
    obtain ⟨h1, h2, h3⟩ := gl2Chi_pairwise_ne
    simp [h1, h2, h3]

@[simp]
private lemma mem_gl2WeightSet_iff (χ : ℚˣ →* ℚˣ) :
    χ ∈ gl2WeightSet ↔ χ = gl2ChiPos ∨ χ = 1 ∨ χ = gl2ChiNeg := by
  simp [gl2WeightSet]

/-- Cocharacter pairing on `ℚˣ →* ℚˣ` defined by the `2`-adic valuation at `2 : ℚˣ`. -/
noncomputable def gl2CocharPairing : (ℚˣ →* ℚˣ) →* Multiplicative ℤ where
  toFun χ := Multiplicative.ofAdd (padicValRat 2 (χ (Units.mk0 2 (by norm_num))))
  map_one' := by simp [padicValRat.one]
  map_mul' χ₁ χ₂ := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp only [MonoidHom.mul_apply, Units.val_mul]
    rw [padicValRat.mul (Units.ne_zero _) (Units.ne_zero _), ofAdd_add]

@[simp]
private lemma gl2CocharPairing_gl2ChiPos : (gl2CocharPairing gl2ChiPos).toAdd = 1 := by
  simp only [gl2CocharPairing, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, gl2ChiPos,
    MonoidHom.id_apply, Units.val_mk0]
  simpa using padicValRat.self (p := 2) (by norm_num)

@[simp]
private lemma gl2CocharPairing_gl2ChiNeg : (gl2CocharPairing gl2ChiNeg).toAdd = -1 := by
  simp only [gl2CocharPairing, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, gl2ChiNeg,
    Units.val_inv_eq_inv_val, Units.val_mk0, padicValRat.inv]
  simpa using congr_arg Neg.neg (padicValRat.self (p := 2) (by norm_num))

private lemma single_01_mem_charWeightSpace (a : ℚ) :
    Matrix.single 0 1 a ∈
      Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) gl2ChiPos := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2ChiPos]

private lemma single_10_mem_charWeightSpace (a : ℚ) :
    Matrix.single 1 0 a ∈
      Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) gl2ChiNeg := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp [gl2ChiNeg, mul_comm]
  · simp

private lemma single_diag_mem_charWeightSpace (a d : ℚ) :
    Matrix.single 0 0 a + Matrix.single 1 1 d ∈
      Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) (1 : ℚˣ →* ℚˣ) := by
  intro t
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Units.val_inv_eq_inv_val]
    field_simp
  · simp
  · simp
  · simp

/-- The weight spaces in `gl2WeightSet` span all of `M₂(ℚ)`. -/
theorem gl2Ad_iSup_charWeightSpace_eq_top :
    ⨆ χ ∈ gl2WeightSet,
      Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) χ = ⊤ := by
  refine eq_top_iff.mpr fun X _ ↦ ?_
  have hdecomp : X = Matrix.single 0 1 (X 0 1) +
      (Matrix.single 0 0 (X 0 0) + Matrix.single 1 1 (X 1 1)) + Matrix.single 1 0 (X 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.mem_iSup_of_mem gl2ChiPos
      (Submodule.mem_iSup_of_mem (by simp) (single_01_mem_charWeightSpace _))
  · exact Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by simp) (single_diag_mem_charWeightSpace _ _))
  · exact Submodule.mem_iSup_of_mem gl2ChiNeg
      (Submodule.mem_iSup_of_mem (by simp) (single_10_mem_charWeightSpace _))

/-- The concrete minuscule unipotent Lie subalgebra of `M₂(ℚ)` (strictly upper triangular). -/
noncomputable def gl2CocharUnipotent : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  LieSubalgebra.cocharUnipotentLieSubalgebra gl2Ad gl2WeightSet
    gl2Ad_iSup_charWeightSpace_eq_top gl2CocharPairing

/-- Positive `[Nontrivial]` witness: `gl2CocharUnipotent` is nontrivial (contains `E_{01}`). -/
instance nontrivial_gl2CocharUnipotent : Nontrivial gl2CocharUnipotent := by
  have hmem : Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∈ gl2CocharUnipotent := by
    change Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∈
      (gl2CocharUnipotent : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    rw [gl2CocharUnipotent, LieSubalgebra.cocharUnipotentLieSubalgebra_toSubmodule]
    exact Submodule.mem_iSup_of_mem gl2ChiPos
      (Submodule.mem_iSup_of_mem (by simp) (single_01_mem_charWeightSpace 1))
  have hne : (⟨Matrix.single 0 1 1, hmem⟩ : gl2CocharUnipotent) ≠ 0 := by
    intro h
    have h01 := congr_arg (fun M : gl2CocharUnipotent ↦ M.1 0 1) h
    simp at h01
  exact ⟨⟨_, 0, hne⟩⟩

/-- The concrete unipotent Lie subalgebra `gl2CocharUnipotent` is abelian (minuscule grading). -/
theorem isLieAbelian_gl2CocharUnipotent : IsLieAbelian gl2CocharUnipotent := by
  refine LieSubalgebra.isLieAbelian_cocharUnipotentLieSubalgebra gl2Ad gl2WeightSet
    gl2Ad_iSup_charWeightSpace_eq_top gl2CocharPairing fun χ hχ ↦ ?_
  rw [mem_gl2WeightSet_iff] at hχ
  rcases hχ with rfl | rfl | rfl <;> simp

/-- `gl2CocharUnipotent` has dimension `1` over `ℚ`. -/
theorem finrank_gl2CocharUnipotent : Module.finrank ℚ gl2CocharUnipotent = 1 := by
  have hsub : (gl2CocharUnipotent : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) =
      ℚ ∙ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) := by
    rw [gl2CocharUnipotent, LieSubalgebra.cocharUnipotentLieSubalgebra_toSubmodule]
    have hfilt : gl2WeightSet.filter (fun χ ↦ 0 < (gl2CocharPairing χ).toAdd) = {gl2ChiPos} := by
      ext χ
      simp only [Finset.mem_filter, mem_gl2WeightSet_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hpos⟩
        · rfl
        · simp at hpos
        · simp at hpos
      · rintro rfl
        simp
    rw [hfilt]
    have hsup : (⨆ χ ∈ ({gl2ChiPos} : Finset (ℚˣ →* ℚˣ)),
        Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) χ) =
        Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) gl2ChiPos := by
      simp
    rw [hsup]
    refine le_antisymm (fun X hX ↦ ?_)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (single_01_mem_charWeightSpace 1)))
    have h2 := hX (Units.mk0 2 (by norm_num))
    have h00 := congr_fun (congr_fun h2 0) 0
    have h10 := congr_fun (congr_fun h2 1) 0
    have h11 := congr_fun (congr_fun h2 1) 1
    simp only [MonoidHom.comp_apply, LieEquiv.toEndHom_apply, gl2ChiPos, MonoidHom.id_apply,
      Units.val_inv_eq_inv_val, Units.val_mk0, Matrix.smul_apply, smul_eq_mul,
      gl2Ad_apply_entry] at h00 h10 h11
    norm_num at h00 h10 h11
    have hX00 : X 0 0 = 0 := by linarith
    have hX10 : X 1 0 = 0 := by linarith
    have hX11 : X 1 1 = 0 := by linarith
    have hXeq : X = X 0 1 • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hX00, hX10, hX11]
    rw [hXeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let e : (gl2CocharUnipotent : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ≃ₗ[ℚ]
      ↥(ℚ ∙ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) :=
    LinearEquiv.ofEq (gl2CocharUnipotent : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) _ hsub
  change Module.finrank ℚ (gl2CocharUnipotent : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) = 1
  rw [e.finrank_eq]
  exact finrank_span_singleton (by
    intro h
    have := congr_fun (congr_fun h 0) 1
    simp at this)

/-- Sharpness witness for `1 ∉ Φ`: the Levi subalgebra (`(μ χ).toAdd = 0`, where `1 ∈ Φ`)
contains a nonzero `ℚˣ`-fixed vector. -/
theorem exists_nonzero_fixed_gl2CocharLevi :
    ∃ X ∈ LieSubalgebra.cocharLeviLieSubalgebra gl2Ad gl2WeightSet
        gl2Ad_iSup_charWeightSpace_eq_top gl2CocharPairing,
      X ≠ 0 ∧ ∀ t : ℚˣ, gl2Ad t X = X := by
  refine ⟨Matrix.single 0 0 1, ?_, ?_, ?_⟩
  · change Matrix.single (0 : Fin 2) 0 (1 : ℚ) ∈
      (LieSubalgebra.cocharLeviLieSubalgebra gl2Ad gl2WeightSet
        gl2Ad_iSup_charWeightSpace_eq_top gl2CocharPairing :
        Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    rw [LieSubalgebra.cocharLeviLieSubalgebra_toSubmodule]
    exact Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by simp) (by simpa using single_diag_mem_charWeightSpace 1 0))
  · intro h
    have := congr_fun (congr_fun h 0) 0
    simp at this
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Units.val_inv_eq_inv_val]

/-- Sharpness witness for `0 < (μ χ).toAdd`: the parabolic subalgebra (`0 ≤ (μ χ).toAdd`) is
not abelian. -/
theorem not_isLieAbelian_gl2CocharParabolic :
    ¬ IsLieAbelian (LieSubalgebra.cocharParabolicLieSubalgebra gl2Ad gl2WeightSet
      gl2Ad_iSup_charWeightSpace_eq_top gl2CocharPairing) := by
  intro hab
  set P := LieSubalgebra.cocharParabolicLieSubalgebra gl2Ad gl2WeightSet
    gl2Ad_iSup_charWeightSpace_eq_top gl2CocharPairing
  have h00 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) ∈ P := by
    change _ ∈ (P : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    rw [LieSubalgebra.cocharParabolicLieSubalgebra_toSubmodule]
    exact Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by simp) (by simpa using single_diag_mem_charWeightSpace 1 0))
  have h01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) ∈ P := by
    change _ ∈ (P : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    rw [LieSubalgebra.cocharParabolicLieSubalgebra_toSubmodule]
    exact Submodule.mem_iSup_of_mem gl2ChiPos
      (Submodule.mem_iSup_of_mem (by simp) (single_01_mem_charWeightSpace 1))
  have htriv : ⁅(⟨Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ), h00⟩ : P),
      (⟨Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ), h01⟩ : P)⁆ = 0 :=
    hab.trivial _ _
  have hmat : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 0 1 1 -
      Matrix.single 0 1 1 * Matrix.single 0 0 1 = 0 := congr_arg Subtype.val htriv
  have h01' := congr_fun (congr_fun hmat 0) 1
  simp at h01'

/-- Every `ℚˣ`-fixed element of `gl2CocharUnipotent` is zero. -/
theorem eq_zero_of_forall_gl2Ad_eq_self_mem_gl2CocharUnipotent
    {X : Matrix (Fin 2) (Fin 2) ℚ} (hX : X ∈ gl2CocharUnipotent)
    (hfix : ∀ t : ℚˣ, gl2Ad t X = X) : X = 0 := by
  have h1 : (1 : ℚˣ →* ℚˣ) ∉ gl2WeightSet.filter (fun χ ↦ 0 < (gl2CocharPairing χ).toAdd) := by
    simp [map_one]
  have hX' : X ∈ ⨆ χ ∈ gl2WeightSet.filter (fun χ ↦ 0 < (gl2CocharPairing χ).toAdd),
      Module.charWeightSpace (LieEquiv.toEndHom.comp gl2Ad) χ := by
    rw [← LieSubalgebra.cocharUnipotentLieSubalgebra_toSubmodule]
    exact hX
  rw [← Submodule.mem_bot ℚ,
    ← Module.forall_sub_mem_charWeightSpace_iff (LieEquiv.toEndHom.comp gl2Ad) h1
      (W₂ := ⊥) (fun _ _ hx ↦ by simp_all) hX']
  intro t
  simp [hfix t]

end Gl2Witness

end Matrix
