module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.FrobeniusTwist.Corestrict
public import TauCeti.Algebra.CharP.Frobenius.Bialgebra
public import TauCeti.Algebra.Coalgebra.Comodule.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space

/-!
# Frobenius Twist Functors, Torus Weight Dilation, and Formal Character Frobenius Law

This module develops finite-field Frobenius twist functors on comodules, torus weight-scaling
bialgebra endomorphisms, exact weight-space dilation under corestriction, and the modulo-`p`
formal character Frobenius power law:

1. **Iterated Frobenius bialgebra endomorphisms and Frobenius twist functors**:
   `TauCeti.iterateFrobeniusBialgHom K S r : S →ₐc[K] S` raises elements of a commutative
   `K`-bialgebra over a finite field `K` to the `(#K) ^ r`-th power, inducing the strong monoidal
   Frobenius twist endofunctors `TauCeti.ComoduleCat.frobeniusTwist`,
   `TauCeti.ComoduleCat.frobeniusTwistIter`, `TauCeti.FGComoduleCat.frobeniusTwist`, and
   `TauCeti.FGComoduleCat.frobeniusTwistIter` with natural unit and additive-composition
   isomorphisms (`frobeniusTwistIterZeroIso`, `frobeniusTwistIterAddIso`).
2. **Torus weight-scaling bialgebra endomorphisms and characteristic-`p` Frobenius coincidence**:
   `MonoidAlgebra.powBialgHom R G n` (sending `single g r ↦ single (g ^ n) r`) and its additive
   counterpart `AddMonoidAlgebra.nsmulBialgHom R Λ n` (sending `single lam r ↦ single (n • lam) r`)
   coincide over `ZMod p` for `[Fact p.Prime]` with `TauCeti.frobeniusBialgHom` and
   `TauCeti.iterateFrobeniusBialgHom` at exponents `p` and `p ^ r`.
3. **Weight-space dilation, formal character Frobenius law, and rank-`1` torus witnesses**:
   transport of group-like elements `CoalgHom.mapGroupLike` with
   `GroupLike.weightSpace c ≤ GroupLike.weightSpace (f.mapGroupLike c)` under
   `Comodule.Corestrict`, exact weight-projection summation and weight-space supremum
   decomposition `weightSpace R H (Corestrict (mapDomainBialgHom R φ).toCoalgHom M) h =
   ⨆ (g : G) (_ : φ g = h), weightSpace R G M g` over any `CommSemiring R` (specializing to
   `powBialgHom` and injective weight-scaling maps), the modulo-`p` formal character Frobenius
   power law on `AddMonoidAlgebra ℤ Λ` (contrasted with non-equality over `ℤ`), and `[Nontrivial]`
   positive/negative witnesses on `G = Multiplicative ℤ` showing weight dilation
   `{1, -1} ↦ {p, -p}` and vanishing at weight `1`.

## Main declarations

* `TauCeti.iterateFrobeniusBialgHom`, `TauCeti.ComoduleCat.frobeniusTwist`,
  `TauCeti.ComoduleCat.frobeniusTwistIter`, `TauCeti.FGComoduleCat.frobeniusTwist`,
  `TauCeti.FGComoduleCat.frobeniusTwistIter`,
  `TauCeti.FGComoduleCat.frobeniusTwistIterZeroIso`,
  `TauCeti.FGComoduleCat.frobeniusTwistIterAddIso`: iterated finite-field Frobenius bialgebra
  endomorphisms and strong monoidal Frobenius twist functors on `ComoduleCat` and `FGComoduleCat`.
* `MonoidAlgebra.powBialgHom`, `AddMonoidAlgebra.nsmulBialgHom`,
  `TauCeti.frobeniusBialgHom_monoidAlgebra_zmod_eq_powBialgHom`,
  `TauCeti.iterateFrobeniusBialgHom_monoidAlgebra_zmod_eq_powBialgHom`,
  `TauCeti.frobeniusBialgHom_addMonoidAlgebra_zmod_eq_nsmulBialgHom`,
  `TauCeti.iterateFrobeniusBialgHom_addMonoidAlgebra_zmod_eq_nsmulBialgHom`: torus weight-scaling
  bialgebra endomorphisms and characteristic-`p` Frobenius coincidence over `ZMod p`.
* `CoalgHom.mapGroupLike`, `GroupLike.weightSpace_le_corestrict`,
  `TauCeti.Comodule.weightProj_corestrict_mapDomainBialgHom`,
  `TauCeti.Comodule.weightSpace_corestrict_mapDomainBialgHom`,
  `TauCeti.Comodule.weightSpace_corestrict_powBialgHom`,
  `AddMonoidAlgebra.mapRingHom_zmod_mapDomain_nsmul_eq_pow`,
  `AddMonoidAlgebra.mapDomain_nsmul_one_add_single_ne_pow`,
  `TauCeti.Comodule.multiplicativeInt_powBialgHom_weight_witness`: exact weight-space dilation
  under corestriction, modulo-`p` formal character Frobenius power law, and torus witnesses.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-! ### Iterated finite-field Frobenius bialgebra endomorphisms and Frobenius twists -/

namespace TauCeti

section IterateFrobeniusBialgHom

universe u v

variable (K : Type u) [Field K] [Fintype K] (S : Type v) [CommSemiring S] [Bialgebra K S]

/-- The **`r`-fold iterated Frobenius bialgebra endomorphism** of a commutative `K`-bialgebra `S`
over a finite field `K`, defined recursively by `0 ↦ BialgHom.id K S` and
`r + 1 ↦ (frobeniusBialgHom K S).comp (iterateFrobeniusBialgHom K S r)`. -/
noncomputable def iterateFrobeniusBialgHom : ℕ → S →ₐc[K] S
  | 0 => BialgHom.id K S
  | r + 1 => (frobeniusBialgHom K S).comp (iterateFrobeniusBialgHom r)

@[simp, grind =]
theorem iterateFrobeniusBialgHom_zero :
    iterateFrobeniusBialgHom K S 0 = BialgHom.id K S := rfl

/-- Recursive step for `iterateFrobeniusBialgHom`: the `(r + 1)`-fold iterate composes
`frobeniusBialgHom K S` with the `r`-fold iterate. -/
theorem iterateFrobeniusBialgHom_succ (r : ℕ) :
    iterateFrobeniusBialgHom K S (r + 1) =
      (frobeniusBialgHom K S).comp (iterateFrobeniusBialgHom K S r) := rfl

@[simp, grind =]
theorem iterateFrobeniusBialgHom_one :
    iterateFrobeniusBialgHom K S 1 = frobeniusBialgHom K S := by
  ext x
  simp [iterateFrobeniusBialgHom_succ]

/-- `iterateFrobeniusBialgHom K S r` raises every element `x : S` to `x ^ (Fintype.card K ^ r)`. -/
@[simp, grind =]
theorem iterateFrobeniusBialgHom_apply (r : ℕ) (x : S) :
    iterateFrobeniusBialgHom K S r x = x ^ (Fintype.card K ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterateFrobeniusBialgHom_succ, BialgHom.comp_apply, ih, frobeniusBialgHom_apply,
      ← pow_mul, pow_succ]

/-- Addition law for `iterateFrobeniusBialgHom` under composition. -/
theorem iterateFrobeniusBialgHom_add (r s : ℕ) :
    iterateFrobeniusBialgHom K S (r + s) =
      (iterateFrobeniusBialgHom K S r).comp (iterateFrobeniusBialgHom K S s) := by
  ext x
  simp only [iterateFrobeniusBialgHom_apply, BialgHom.comp_apply, ← pow_mul]
  rw [pow_add, mul_comm]

namespace ComoduleCat

/-- Single-step **Frobenius twist functor** `M ↦ M^{(1)}` on all right `S`-comodules over a finite
field `K`, defined by corestriction along `(frobeniusBialgHom K S).toCoalgHom`. -/
noncomputable def frobeniusTwist :
    ComoduleCat.{u, v, u} K S ⥤ ComoduleCat.{u, v, u} K S :=
  corestrict (frobeniusBialgHom K S).toCoalgHom

theorem frobeniusTwist_def :
    frobeniusTwist K S = corestrict (frobeniusBialgHom K S).toCoalgHom := rfl

/-- Strong monoidality of `ComoduleCat.frobeniusTwist K S`. -/
noncomputable instance instMonoidalFrobeniusTwist :
    (frobeniusTwist K S).Monoidal :=
  inferInstanceAs (corestrict (frobeniusBialgHom K S).toCoalgHom).Monoidal

/-- Iterated **`r`-fold Frobenius twist functor** `M ↦ M^{(r)}` on `ComoduleCat K S`. -/
noncomputable def frobeniusTwistIter (r : ℕ) :
    ComoduleCat.{u, v, u} K S ⥤ ComoduleCat.{u, v, u} K S :=
  corestrict (iterateFrobeniusBialgHom K S r).toCoalgHom

theorem frobeniusTwistIter_def (r : ℕ) :
    frobeniusTwistIter K S r = corestrict (iterateFrobeniusBialgHom K S r).toCoalgHom := rfl

/-- Strong monoidality of `ComoduleCat.frobeniusTwistIter K S r`. -/
noncomputable instance instMonoidalFrobeniusTwistIter (r : ℕ) :
    (frobeniusTwistIter K S r).Monoidal :=
  inferInstanceAs (corestrict (iterateFrobeniusBialgHom K S r).toCoalgHom).Monoidal

end ComoduleCat

namespace FGComoduleCat

/-- Single-step **Frobenius twist functor** `M ↦ M^{(1)}` on finitely generated right
`S`-comodules over a finite field `K`, defined by corestriction along
`(frobeniusBialgHom K S).toCoalgHom`. -/
noncomputable def frobeniusTwist :
    FGComoduleCat.{u, v, u} K S ⥤ FGComoduleCat.{u, v, u} K S :=
  corestrict (frobeniusBialgHom K S).toCoalgHom

theorem frobeniusTwist_def :
    frobeniusTwist K S = corestrict (frobeniusBialgHom K S).toCoalgHom := rfl

/-- Strong monoidality of `FGComoduleCat.frobeniusTwist K S`. -/
noncomputable instance instMonoidalFrobeniusTwist :
    (frobeniusTwist K S).Monoidal :=
  inferInstanceAs (corestrict (frobeniusBialgHom K S).toCoalgHom).Monoidal

/-- Iterated **`r`-fold Frobenius twist functor** `M ↦ M^{(r)}` on `FGComoduleCat K S`, defined by
corestriction along `(iterateFrobeniusBialgHom K S r).toCoalgHom`. -/
noncomputable def frobeniusTwistIter (r : ℕ) :
    FGComoduleCat.{u, v, u} K S ⥤ FGComoduleCat.{u, v, u} K S :=
  corestrict (iterateFrobeniusBialgHom K S r).toCoalgHom

theorem frobeniusTwistIter_def (r : ℕ) :
    frobeniusTwistIter K S r = corestrict (iterateFrobeniusBialgHom K S r).toCoalgHom := rfl

/-- Strong monoidality of `FGComoduleCat.frobeniusTwistIter K S r`. -/
noncomputable instance instMonoidalFrobeniusTwistIter (r : ℕ) :
    (frobeniusTwistIter K S r).Monoidal :=
  inferInstanceAs (corestrict (iterateFrobeniusBialgHom K S r).toCoalgHom).Monoidal

@[simp, grind =]
theorem frobeniusTwistIter_one :
    frobeniusTwistIter K S 1 = frobeniusTwist K S := by
  rw [frobeniusTwistIter_def, iterateFrobeniusBialgHom_one, frobeniusTwist_def]

/-- Zeroth Frobenius twist `M^{(0)}` is naturally isomorphic to the identity functor. -/
noncomputable def frobeniusTwistIterZeroIso :
    frobeniusTwistIter K S 0 ≅ 𝟭 (FGComoduleCat.{u, v, u} K S) :=
  corestrictIdIso

/-- Iterated Frobenius twists compose additively: `M^{(r + s)} ≅ (M^{(s)})^{(r)}`. -/
noncomputable def frobeniusTwistIterAddIso (r s : ℕ) :
    frobeniusTwistIter K S (r + s) ≅
      frobeniusTwistIter K S s ⋙ frobeniusTwistIter K S r :=
  eqToIso (by rw [frobeniusTwistIter_def, iterateFrobeniusBialgHom_add]; rfl) ≪≫
    corestrictCompIso (iterateFrobeniusBialgHom K S s).toCoalgHom
      (iterateFrobeniusBialgHom K S r).toCoalgHom

end FGComoduleCat

end IterateFrobeniusBialgHom

end TauCeti

/-! ### Torus weight-scaling bialgebra endomorphism and characteristic-`p` Frobenius coincidence -/

namespace MonoidAlgebra

section PowBialgHom

variable (R : Type*) [CommSemiring R] (G : Type*) [CommMonoid G]

/-- The **`n`-th power weight-scaling bialgebra endomorphism** of `MonoidAlgebra R G` for a
commutative monoid `G`, induced by `powMonoidHom n : G →* G` via `MonoidAlgebra.mapDomainBialgHom`
and sending `single g r ↦ single (g ^ n) r`. -/
noncomputable def powBialgHom (n : ℕ) : MonoidAlgebra R G →ₐc[R] MonoidAlgebra R G :=
  mapDomainBialgHom R (powMonoidHom n)

theorem powBialgHom_def (n : ℕ) :
    powBialgHom R G n = mapDomainBialgHom R (powMonoidHom n) := rfl

@[simp, grind =]
theorem powBialgHom_single (n : ℕ) (g : G) (r : R) :
    powBialgHom R G n (single g r) = single (g ^ n) r :=
  mapDomainBialgHom_single (powMonoidHom n) g r

@[simp, grind =]
theorem powBialgHom_one :
    powBialgHom R G 1 = BialgHom.id R (MonoidAlgebra R G) := by
  rw [powBialgHom_def]
  have h1 : (powMonoidHom 1 : G →* G) = MonoidHom.id G := by ext g; simp
  rw [h1, mapDomainBialgHom_id]

/-- Multiplicativity in the exponent: composing `powBialgHom R G m` with `powBialgHom R G n` yields
`powBialgHom R G (n * m)`. -/
theorem powBialgHom_mul (m n : ℕ) :
    powBialgHom R G (n * m) = (powBialgHom R G m).comp (powBialgHom R G n) := by
  rw [powBialgHom_def, powBialgHom_def, powBialgHom_def, ← mapDomainBialgHom_comp]
  congr 1
  ext g
  simp [pow_mul]

end PowBialgHom

end MonoidAlgebra

namespace AddMonoidAlgebra

section NsmulBialgHom

variable (R : Type*) [CommSemiring R] (Λ : Type*) [AddCommMonoid Λ]

/-- The **`n`-dilation bialgebra endomorphism** of `AddMonoidAlgebra R Λ` for an additive
commutative monoid `Λ`, induced by `nsmulAddMonoidHom n : Λ →+ Λ` and sending
`single lam r ↦ single (n • lam) r`. -/
noncomputable def nsmulBialgHom (n : ℕ) :
    AddMonoidAlgebra R Λ →ₐc[R] AddMonoidAlgebra R Λ :=
  mapDomainBialgHom R (nsmulAddMonoidHom n)

theorem nsmulBialgHom_def (n : ℕ) :
    nsmulBialgHom R Λ n = mapDomainBialgHom R (nsmulAddMonoidHom n) := rfl

@[simp, grind =]
theorem nsmulBialgHom_single (n : ℕ) (lam : Λ) (r : R) :
    nsmulBialgHom R Λ n (single lam r) = single (n • lam) r :=
  mapDomainBialgHom_single (nsmulAddMonoidHom n) lam r

@[simp, grind =]
theorem nsmulBialgHom_one :
    nsmulBialgHom R Λ 1 = BialgHom.id R (AddMonoidAlgebra R Λ) := by
  rw [nsmulBialgHom_def]
  have h1 : (nsmulAddMonoidHom 1 : Λ →+ Λ) = AddMonoidHom.id Λ := by ext lam; simp
  rw [h1, mapDomainBialgHom_id]

/-- Multiplicativity of `nsmulBialgHom` in the scaling factor. -/
theorem nsmulBialgHom_mul (m n : ℕ) :
    nsmulBialgHom R Λ (n * m) = (nsmulBialgHom R Λ m).comp (nsmulBialgHom R Λ n) := by
  rw [nsmulBialgHom_def, nsmulBialgHom_def, nsmulBialgHom_def, ← mapDomainBialgHom_comp]
  congr 1
  ext lam
  simp [mul_nsmul]

end NsmulBialgHom

end AddMonoidAlgebra

namespace TauCeti

section FrobeniusCoincidence

variable (p : ℕ) [Fact p.Prime]

/-- **Characteristic-`p` Frobenius coincidence on `MonoidAlgebra (ZMod p) G`**: the finite-field
Frobenius bialgebra endomorphism of `(ZMod p)[G]` coincides with the `p`-th power weight-scaling
map `MonoidAlgebra.powBialgHom (ZMod p) G p`. -/
theorem frobeniusBialgHom_monoidAlgebra_zmod_eq_powBialgHom (G : Type*) [CommMonoid G] :
    frobeniusBialgHom (ZMod p) (MonoidAlgebra (ZMod p) G) =
      MonoidAlgebra.powBialgHom (ZMod p) G p := by
  apply BialgHom.coe_toAlgHom_injective
  ext g
  rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, frobeniusBialgHom_apply, ZMod.card p,
    MonoidAlgebra.powBialgHom_single, MonoidAlgebra.single_pow, one_pow]

/-- **Iterated characteristic-`p` Frobenius coincidence on `MonoidAlgebra (ZMod p) G`**: the
`r`-fold Frobenius bialgebra endomorphism on `MonoidAlgebra (ZMod p) G` coincides with
`MonoidAlgebra.powBialgHom (ZMod p) G (p ^ r)`. -/
theorem iterateFrobeniusBialgHom_monoidAlgebra_zmod_eq_powBialgHom (G : Type*) [CommMonoid G]
    (r : ℕ) :
    iterateFrobeniusBialgHom (ZMod p) (MonoidAlgebra (ZMod p) G) r =
      MonoidAlgebra.powBialgHom (ZMod p) G (p ^ r) := by
  apply BialgHom.coe_toAlgHom_injective
  ext g
  rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, iterateFrobeniusBialgHom_apply, ZMod.card p,
    MonoidAlgebra.powBialgHom_single, MonoidAlgebra.single_pow, one_pow]

/-- **Characteristic-`p` Frobenius coincidence on `AddMonoidAlgebra (ZMod p) Λ`**: the finite-field
Frobenius bialgebra endomorphism of `(ZMod p)[Λ]` coincides with
`AddMonoidAlgebra.nsmulBialgHom (ZMod p) Λ p`. -/
theorem frobeniusBialgHom_addMonoidAlgebra_zmod_eq_nsmulBialgHom (Λ : Type*) [AddCommMonoid Λ] :
    frobeniusBialgHom (ZMod p) (AddMonoidAlgebra (ZMod p) Λ) =
      AddMonoidAlgebra.nsmulBialgHom (ZMod p) Λ p := by
  apply BialgHom.coe_toAlgHom_injective
  ext lam
  rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, frobeniusBialgHom_apply, ZMod.card p,
    AddMonoidAlgebra.nsmulBialgHom_single, AddMonoidAlgebra.single_pow, one_pow]

/-- **Iterated characteristic-`p` Frobenius coincidence on `AddMonoidAlgebra (ZMod p) Λ`**: the
`r`-fold Frobenius bialgebra endomorphism on `AddMonoidAlgebra (ZMod p) Λ` coincides with
`AddMonoidAlgebra.nsmulBialgHom (ZMod p) Λ (p ^ r)`. -/
theorem iterateFrobeniusBialgHom_addMonoidAlgebra_zmod_eq_nsmulBialgHom (Λ : Type*)
    [AddCommMonoid Λ] (r : ℕ) :
    iterateFrobeniusBialgHom (ZMod p) (AddMonoidAlgebra (ZMod p) Λ) r =
      AddMonoidAlgebra.nsmulBialgHom (ZMod p) Λ (p ^ r) := by
  apply BialgHom.coe_toAlgHom_injective
  ext lam
  rw [BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom, iterateFrobeniusBialgHom_apply, ZMod.card p,
    AddMonoidAlgebra.nsmulBialgHom_single, AddMonoidAlgebra.single_pow, one_pow]

end FrobeniusCoincidence

end TauCeti

/-! ### Group-like transport, weight-space dilation, and formal character Frobenius law -/

namespace CoalgHom

section MapGroupLike

variable {R C D E : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- Transport of group-like elements `GroupLike R C → GroupLike R D` along a coalgebra
homomorphism `f : C →ₗc[R] D`. -/
def mapGroupLike (f : C →ₗc[R] D) (c : GroupLike R C) : GroupLike R D :=
  ⟨f c.val, c.isGroupLikeElem_val.map f⟩

theorem mapGroupLike_def (f : C →ₗc[R] D) (c : GroupLike R C) :
    f.mapGroupLike c = ⟨f c.val, c.isGroupLikeElem_val.map f⟩ := rfl

@[simp, grind =]
theorem val_mapGroupLike (f : C →ₗc[R] D) (c : GroupLike R C) :
    (f.mapGroupLike c).val = f c.val := rfl

@[simp, grind =]
theorem mapGroupLike_id (c : GroupLike R C) :
    (CoalgHom.id R C).mapGroupLike c = c :=
  GroupLike.ext rfl

@[simp, grind =]
theorem mapGroupLike_comp (g : D →ₗc[R] E) (f : C →ₗc[R] D) (c : GroupLike R C) :
    (g.comp f).mapGroupLike c = g.mapGroupLike (f.mapGroupLike c) :=
  GroupLike.ext rfl

end MapGroupLike

end CoalgHom

namespace GroupLike

section CorestrictWeightSpace

variable {R C D M : Type*} [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid M] [Module R M] [cM : TauCeti.Comodule R C M]

/-- Corestricting a right `C`-comodule `M` along `f : C →ₗc[R] D` maps the `c`-weight space into
the `(f.mapGroupLike c)`-weight space. -/
theorem weightSpace_le_corestrict (f : C →ₗc[R] D) (c : GroupLike R C) :
    @weightSpace R C M _ _ _ _ _ _ cM c ≤
      @weightSpace R D M _ _ _ _ _ _ (TauCeti.Comodule.Corestrict f) (f.mapGroupLike c) := by
  let _ : TauCeti.Comodule R D M := TauCeti.Comodule.Corestrict f
  intro m hm
  rw [mem_weightSpace] at hm ⊢
  rw [TauCeti.Comodule.corestrict_coact_apply, hm, TensorProduct.map_tmul]
  rfl

end CorestrictWeightSpace

end GroupLike

namespace TauCeti.Comodule

section MonoidAlgebraWeightDilation

universe u v w x

variable {R : Type u} [CommSemiring R]
variable {G : Type v} {H : Type w} [Monoid G] [Monoid H]
variable {M : Type x} [AddCommMonoid M] [Module R M] [cM : Comodule R (MonoidAlgebra R G) M]

/-- Under corestriction of `M` along `MonoidAlgebra.mapDomainBialgHom R φ` for `φ : G →* H`,
the `h`-weight projection equals the finite sum of the `g`-weight projections over all `g` in the
support of `weightDecomposition R G M m` satisfying `φ g = h`. -/
theorem weightProj_corestrict_mapDomainBialgHom (φ : G →* H) (h : H) (m : M) :
    @weightProj R H M _ _ _ (Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom) h m =
      (weightDecomposition R G M m).sum fun g v ↦
        (by classical exact if φ g = h then v else 0) := by
  classical
  let _ : Comodule R (MonoidAlgebra R H) M :=
    Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom
  conv_lhs => rw [← weightDecomposition_sum (R := R) (G := G) (V := M) m]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [weightDecomposition_apply]
  have hmem : weightProj R G M g m ∈ weightSpace R G M g := weightProj_mem_weightSpace g m
  have hsingle : (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom
      (MonoidAlgebra.single g (1 : R)) = MonoidAlgebra.single (φ g) (1 : R) := by
    rw [BialgHom.toCoalgHom_apply, MonoidAlgebra.mapDomainBialgHom_single]
  have hcoact : coact (R := R) (C := MonoidAlgebra R H) (weightProj R G M g m) =
      weightProj R G M g m ⊗ₜ[R] MonoidAlgebra.single (φ g) (1 : R) := by
    rw [corestrict_coact_apply, mem_weightSpace.mp hmem, TensorProduct.map_tmul]
    simp [hsingle]
  have hw_core : weightProj R G M g m ∈ weightSpace R H M (φ g) := mem_weightSpace.mpr hcoact
  by_cases hφ : φ g = h
  · subst hφ
    rw [ite_eq_left rfl, weightProj_of_mem hw_core]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hφ,
      weightProj_of_mem_of_ne (Ne.symm hφ) hw_core]

/-- **Exact weight-space decomposition under `mapDomainBialgHom`**: for any `CommSemiring R`,
monoids `G, H`, monoid homomorphism `φ : G →* H`, and right `R[G]`-comodule `M`, the `h`-weight
space of `Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom M` equals
`⨆ (g : G) (_ : φ g = h), weightSpace R G M g`. -/
theorem weightSpace_corestrict_mapDomainBialgHom (φ : G →* H) (h : H) :
    @weightSpace R H M _ _ _ (Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom) h =
      ⨆ (g : G) (_ : φ g = h), @weightSpace R G M _ _ _ cM g := by
  classical
  let _ : Comodule R (MonoidAlgebra R H) M :=
    Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom
  refine le_antisymm (fun m hm ↦ ?_) (iSup₂_le fun g hg m hm ↦ ?_)
  · rw [← weightProj_of_mem hm, weightProj_corestrict_mapDomainBialgHom φ h m, Finsupp.sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    by_cases hφ : φ g = h
    · rw [ite_eq_left hφ]
      refine Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hφ ?_)
      rw [weightDecomposition_apply]
      exact weightProj_mem_weightSpace g m
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hφ]
      exact Submodule.zero_mem _
  · subst hg
    have hsingle : (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom
        (MonoidAlgebra.single g (1 : R)) = MonoidAlgebra.single (φ g) (1 : R) := by
      rw [BialgHom.toCoalgHom_apply, MonoidAlgebra.mapDomainBialgHom_single]
    rw [mem_weightSpace] at hm ⊢
    rw [corestrict_coact_apply, hm, TensorProduct.map_tmul]
    simp [hsingle]

/-- When `φ : G →* H` is injective, corestricting `M` along `mapDomainBialgHom R φ` identifies
the `(φ g)`-weight space with `weightSpace R G M g`. -/
theorem weightSpace_corestrict_mapDomain_of_injective {φ : G →* H}
    (hφ : Function.Injective φ) (g : G) :
    @weightSpace R H M _ _ _ (Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom) (φ g) =
      @weightSpace R G M _ _ _ cM g := by
  rw [weightSpace_corestrict_mapDomainBialgHom φ (φ g)]
  refine le_antisymm (iSup₂_le fun g' hg' ↦ ?_)
    (le_iSup₂_of_le g rfl le_rfl)
  rw [hφ hg']

/-- Whenever `h ∉ Set.range φ`, the `h`-weight space of `Corestrict (mapDomainBialgHom R φ) M`
vanishes (`= ⊥`). -/
theorem weightSpace_corestrict_mapDomain_eq_bot_of_notMem_range
    (φ : G →* H) {h : H} (hh : h ∉ Set.range φ) :
    @weightSpace R H M _ _ _
      (Corestrict (MonoidAlgebra.mapDomainBialgHom R φ).toCoalgHom) h = ⊥ := by
  rw [weightSpace_corestrict_mapDomainBialgHom φ h, iSup_eq_bot]
  intro g
  rw [iSup_eq_bot]
  intro hfg
  exact absurd ⟨g, hfg⟩ hh

end MonoidAlgebraWeightDilation

section PowBialgHomWeightDilation

universe u v x

variable {R : Type u} [CommSemiring R] {G : Type v} [CommMonoid G]
variable {M : Type x} [AddCommMonoid M] [Module R M] [cM : Comodule R (MonoidAlgebra R G) M]

/-- **Weight-space dilation under `MonoidAlgebra.powBialgHom R G n`**: for any commutative monoid
`G`, `n : ℕ`, and `h : G`, the `h`-weight space of `Corestrict (powBialgHom R G n).toCoalgHom M`
equals `⨆ (g : G) (_ : g ^ n = h), weightSpace R G M g`. -/
theorem weightSpace_corestrict_powBialgHom (n : ℕ) (h : G) :
    @weightSpace R G M _ _ _ (Corestrict (MonoidAlgebra.powBialgHom R G n).toCoalgHom) h =
      ⨆ (g : G) (_ : g ^ n = h), @weightSpace R G M _ _ _ cM g :=
  @weightSpace_corestrict_mapDomainBialgHom R _ G G _ _ M _ _ cM (powMonoidHom n) h

end PowBialgHomWeightDilation

end TauCeti.Comodule

/-! ### Formal character Frobenius power law on `AddMonoidAlgebra ℤ Λ` -/

namespace AddMonoidAlgebra

section FormalCharacterFrobenius

/-- **Formal character Frobenius power law**: for any additive commutative monoid `Λ`, prime `p`,
exponent `r : ℕ`, and formal character `χ : AddMonoidAlgebra ℤ Λ`, reducing the
`(p ^ r)`-dilated formal character `mapDomain (p ^ r • ·) χ` modulo `p` into
`AddMonoidAlgebra (ZMod p) Λ` equals `(mapRingHom Λ (Int.castRingHom (ZMod p)) χ) ^ (p ^ r)`. -/
theorem mapRingHom_zmod_mapDomain_nsmul_eq_pow {Λ : Type*} [AddCommMonoid Λ] (p : ℕ)
    [Fact p.Prime] (r : ℕ) (χ : AddMonoidAlgebra ℤ Λ) :
    mapRingHom Λ (Int.castRingHom (ZMod p))
        (mapDomain (nsmulAddMonoidHom (p ^ r)) χ) =
      (mapRingHom Λ (Int.castRingHom (ZMod p)) χ) ^ (p ^ r) := by
  let red : AddMonoidAlgebra ℤ Λ →+* AddMonoidAlgebra (ZMod p) Λ :=
    mapRingHom Λ (Int.castRingHom (ZMod p))
  have hcomm : red (mapDomainRingHom ℤ (nsmulAddMonoidHom (p ^ r)) χ) =
      mapDomainRingHom (ZMod p) (nsmulAddMonoidHom (p ^ r)) (red χ) :=
    RingHom.congr_fun (mapRingHom_comp_mapDomainRingHom (Int.castRingHom (ZMod p))
      (nsmulAddMonoidHom (p ^ r))) χ
  change red (mapDomainRingHom ℤ (nsmulAddMonoidHom (p ^ r)) χ) = (red χ) ^ (p ^ r)
  rw [hcomm]
  have hnsmul : mapDomainRingHom (ZMod p) (nsmulAddMonoidHom (p ^ r)) (red χ) =
      nsmulBialgHom (ZMod p) Λ (p ^ r) (red χ) := by
    change (nsmulBialgHom (ZMod p) Λ (p ^ r)).toAlgHom.toRingHom (red χ) = _
    rfl
  rw [hnsmul, ← TauCeti.iterateFrobeniusBialgHom_addMonoidAlgebra_zmod_eq_nsmulBialgHom p Λ r,
    TauCeti.iterateFrobeniusBialgHom_apply, ZMod.card p]

/-- Characteristic-zero non-coincidence witness on `AddMonoidAlgebra ℤ ℤ`: for any prime `p`,
`mapDomain (nsmulAddMonoidHom p) (1 + single 1 1) ≠ (1 + single 1 1) ^ p` in
`AddMonoidAlgebra ℤ ℤ`, showing that modulo-`p` reduction is essential in
`mapRingHom_zmod_mapDomain_nsmul_eq_pow`. -/
theorem mapDomain_nsmul_one_add_single_ne_pow (p : ℕ) [hp : Fact p.Prime] :
    mapDomain (nsmulAddMonoidHom p) (1 + single (1 : ℤ) (1 : ℤ)) ≠
      (1 + single (1 : ℤ) (1 : ℤ)) ^ p := by
  intro heq
  have hp2 : 2 ≤ p := hp.out.two_le
  have hlhs : (mapDomain (nsmulAddMonoidHom p) (1 + single (1 : ℤ) (1 : ℤ))).coeff 1 = 0 := by
    change (mapDomainRingHom ℤ (nsmulAddMonoidHom p)
      (single (0 : ℤ) (1 : ℤ) + single (1 : ℤ) (1 : ℤ))).coeff 1 = 0
    rw [map_add, mapDomainRingHom_apply, mapDomainRingHom_apply, mapDomain_single, mapDomain_single,
      nsmulAddMonoidHom_apply, nsmulAddMonoidHom_apply, nsmul_zero, nsmul_one, coeff_add,
      Finsupp.add_apply, coeff_single, coeff_single, Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), add_zero]
  have hrhs : ((1 + single (1 : ℤ) (1 : ℤ)) ^ p).coeff 1 = (p : ℤ) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, coeff_sum, Finsupp.finsetSum_apply]
    have hmem : 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · rw [single_pow, one_pow, nsmul_one, Nat.choose_one_right, Nat.cast_one, natCast_def,
        single_mul_single, add_zero, one_mul, coeff_single, Finsupp.single_eq_same]
    · intro k _ hk1
      rw [single_pow, one_pow, nsmul_one, natCast_def, single_mul_single, add_zero,
        one_mul, coeff_single, Finsupp.single_eq_of_ne (by omega)]
    · intro hn
      exact absurd hmem hn
  have hcontra := congrArg (fun x : AddMonoidAlgebra ℤ ℤ ↦ x.coeff 1) heq
  rw [hlhs, hrhs] at hcontra
  omega

end FormalCharacterFrobenius

end AddMonoidAlgebra

/-! ### Rank-`1` torus `[Nontrivial]` witnesses on `Multiplicative ℤ` -/

namespace TauCeti.Comodule

section TorusWitness

/-- Weight function `Bool → Multiplicative ℤ` sending `true ↦ ofAdd 1` and
`false ↦ ofAdd (-1)`, modeling the standard `2`-dimensional torus representation with weights
`{1, -1}`. -/
def signedUnitWeight : Bool → Multiplicative ℤ
  | true => Multiplicative.ofAdd 1
  | false => Multiplicative.ofAdd (-1)

@[simp, grind =]
theorem signedUnitWeight_true : signedUnitWeight true = Multiplicative.ofAdd 1 := rfl

@[simp, grind =]
theorem signedUnitWeight_false : signedUnitWeight false = Multiplicative.ofAdd (-1) := rfl

/-- `[Nontrivial]` positive and negative witness on `G = Multiplicative ℤ` over `ZMod p` for any
prime `p`: corestricting the `2`-dimensional comodule with weights `{1, -1}` along
`frobeniusBialgHom (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative ℤ))` produces nontrivial
weight spaces at `ofAdd p` and `ofAdd (-p)` while the weight space at `ofAdd 1` vanishes
(`= ⊥`). -/
theorem multiplicativeInt_powBialgHom_weight_witness (p : ℕ) [hp : Fact p.Prime] :
    let base : Comodule (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative ℤ)) (Bool → ZMod p) :=
      ofWeights (Pi.basisFun (ZMod p) Bool) signedUnitWeight
    let twisted : Comodule (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative ℤ))
        (Bool → ZMod p) :=
      @Corestrict (ZMod p) _ _ _ _ _ _ _ _ _ (Bool → ZMod p) _ _ base
        (TauCeti.frobeniusBialgHom (ZMod p)
          (MonoidAlgebra (ZMod p) (Multiplicative ℤ))).toCoalgHom
    @weightSpace (ZMod p) (Multiplicative ℤ) (Bool → ZMod p) _ _ _ twisted
        (Multiplicative.ofAdd (p : ℤ)) ≠ ⊥ ∧
      @weightSpace (ZMod p) (Multiplicative ℤ) (Bool → ZMod p) _ _ _ twisted
        (Multiplicative.ofAdd (-(p : ℤ))) ≠ ⊥ ∧
      @weightSpace (ZMod p) (Multiplicative ℤ) (Bool → ZMod p) _ _ _ twisted
        (Multiplicative.ofAdd 1) = ⊥ := by
  dsimp only
  let base : Comodule (ZMod p) (MonoidAlgebra (ZMod p) (Multiplicative ℤ)) (Bool → ZMod p) :=
    ofWeights (Pi.basisFun (ZMod p) Bool) signedUnitWeight
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have hpow_inj :
      Function.Injective (powMonoidHom p : Multiplicative ℤ →* Multiplicative ℤ) := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    have hz : (p : ℤ) * Multiplicative.toAdd a = (p : ℤ) * Multiplicative.toAdd b := by
      simpa [powMonoidHom, nsmul_eq_mul] using congrArg Multiplicative.toAdd hab
    exact mul_left_cancel₀ hp0 hz
  rw [TauCeti.frobeniusBialgHom_monoidAlgebra_zmod_eq_powBialgHom p (Multiplicative ℤ),
    MonoidAlgebra.powBialgHom_def]
  have htrue_pow : powMonoidHom p (signedUnitWeight true) = Multiplicative.ofAdd (p : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp [powMonoidHom]
  have hfalse_pow :
      powMonoidHom p (signedUnitWeight false) = Multiplicative.ofAdd (-(p : ℤ)) := by
    apply Multiplicative.toAdd.injective
    simp [powMonoidHom]
  refine ⟨?_, ?_, ?_⟩
  · rw [← htrue_pow,
      @weightSpace_corestrict_mapDomain_of_injective _ _ _ _ _ _ _ _ _ base _ hpow_inj]
    intro hbot
    have hmem := basis_mem_weightSpace_ofWeights (Pi.basisFun (ZMod p) Bool) signedUnitWeight true
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem true
    simp at h1
  · rw [← hfalse_pow,
      @weightSpace_corestrict_mapDomain_of_injective _ _ _ _ _ _ _ _ _ base _ hpow_inj]
    intro hbot
    have hmem := basis_mem_weightSpace_ofWeights (Pi.basisFun (ZMod p) Bool) signedUnitWeight false
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem false
    simp at h1
  · refine @weightSpace_corestrict_mapDomain_eq_bot_of_notMem_range _ _ _ _ _ _ _ _ _ base
      (powMonoidHom p) _ ?_
    rintro ⟨g, hg⟩
    have hz : (p : ℤ) * Multiplicative.toAdd g = 1 := by
      simpa [powMonoidHom, nsmul_eq_mul] using congrArg Multiplicative.toAdd hg
    have hunit : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hz
    omega

end TorusWitness

end TauCeti.Comodule
