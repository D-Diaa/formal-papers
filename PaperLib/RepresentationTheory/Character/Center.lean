module

public import PaperLib.RepresentationTheory.CharacterTable.Center
public import TauCeti.RepresentationTheory.CharacterTable.Values
public import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral

import Mathlib.Data.Fintype.Shrink
import TauCeti.RepresentationTheory.CharacterTable.Degree
import TauCeti.RepresentationTheory.Induction.Clifford.FullInertia
import TauCeti.RepresentationTheory.Induction.Clifford.Surjectivity
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Tensor.External

/-!
# The Character Center over Integral Domains, Schur's Index Divisibility, and Itô's Theorem

Building directly on `PaperLib.RepresentationTheory.CharacterTable.Center`
(`Representation.scalarCenter`, `FDRep.scalarCenter`, `Representation.scalarCenterHom`), this module
extends the theory of the scalar center $Z(\rho)$ to integral domains and proves Schur's central
index divisibility theorem and Itô's abelian normal subgroup degree theorem:

1. **Central quotients and faithful Schur center equality**: $[G, Z(\rho)] \le \ker(\rho)$,
   $Z(\rho) / \ker(\rho) \le Z(G / \ker(\rho))$, $Z(\rho) \le Z(G)$ when $\rho$ is faithful, and
   $Z(\rho) = Z(G)$ when $\rho$ is faithful and finite-dimensional irreducible over an
   algebraically closed field.
2. **Integral-domain scalar character homomorphism and cyclic central quotients**: when $V$ is a
   nontrivial torsion-free module over an integral domain $R$, each $g \in Z(\rho)$ acts by a
   unique unit $\omega_\rho(g) \in R^\times$, defining $\omega_\rho : Z(\rho) \to R^\times$
   (`Representation.domainScalarCenterHom`) with kernel $\ker(\rho) \cap Z(\rho)$ and an injective
   quotient homomorphism $Z(\rho) / \ker(\rho) \hookrightarrow R^\times$
   (`Representation.quotientScalarCenterHom`). Embedding $R$ into its fraction field proves that
   $Z(\rho) / \ker(\rho)$ is cyclic whenever finite; consequently, any finite group admitting a
   faithful irreducible representation over an algebraically closed field has cyclic center, ruling
   out faithful irreducible representations of the Klein four-group $C_2 \times C_2$.
3. **Complex character center locus and unit-norm determinants**: the character center locus
   `Representation.charCenterSet` $\{g \in G \mid \|\chi(g)\| = \|\chi(1)\|\}$ agrees
   unconditionally with $Z(\rho)$ on torsion groups, and $\|\det(\rho(g))\| = 1$ on elements of
   finite order.
4. **Schur's central index divisibility and Itô's abelian normal subgroup degree theorem**: over an
   algebraically closed field $k$ of characteristic zero and a finite group $G$, every
   finite-dimensional irreducible representation $(\rho, V)$ satisfies $\dim_k V \mid [G : Z]$ for
   every central subgroup $Z \le Z(G)$, $\dim_k V \mid [G : Z(\rho)]$, and (Itô, 1951)
   $\dim_k V \mid [G : A]$ for every abelian normal subgroup $A \trianglelefteq G$, witnessed on
   `DihedralGroup 4` and its cyclic rotation subgroup of index $2$.

## Main declarations

* `Representation.charCenterSet`: the complex character center locus
  $\{g \in G \mid \|\chi(g)\| = \|\chi(1)\|\}$.
* `Representation.commutator_top_scalarCenter_le_ker`,
  `Representation.map_mk_scalarCenter_le_center`,
  `Representation.scalarCenter_le_center_of_ker_eq_bot`,
  `Representation.scalarCenter_eq_center_of_ker_eq_bot`:
  commutator and quotient centrality and Schur's faithful center equality.
* `Representation.existsUnique_unit_apply_eq_smul`, `Representation.domainScalarCenterHom`,
  `Representation.ker_domainScalarCenterHom`, `Representation.quotientScalarCenterHom`,
  `Representation.quotientScalarCenterHom_injective`,
  `Representation.isCyclic_quotient_scalarCenter`: integral-domain scalar character homomorphism,
  injective quotient descent, and cyclicity of finite central quotients.
* `Representation.isCyclic_center_of_faithful_isIrreducible`,
  `Representation.not_exists_faithful_isIrreducible_kleinFour`: cyclic center obstruction and
  negative witness on `Multiplicative (ZMod 2 × ZMod 2)`.
* `Representation.coe_scalarCenter_eq_charCenterSet`,
  `Representation.mem_scalarCenter_iff_norm_char_eq_char_one`,
  `Representation.scalarCenter_eq_of_char_eq`, `Representation.norm_det_apply_eq_one`: complex
  character center characterization and unit-norm determinant identity.
* `Representation.finrank_dvd_index_of_le_center`, `Representation.finrank_dvd_index_center`,
  `Representation.finrank_dvd_index_scalarCenter`, `FDRep.finrank_dvd_index_of_le_center`,
  `FDRep.finrank_dvd_index_center`, `FDRep.finrank_dvd_index_scalarCenter`: Schur's central index
  divisibility theorem.
* `FDRep.finrank_dvd_index_of_normal_of_isMulCommutative`,
  `Representation.finrank_dvd_index_of_normal_of_isMulCommutative`,
  `FDRep.finrank_dihedralFourTwoDim_dvd_index_rotations`,
  `FDRep.exists_mem_and_exists_not_mem_scalarCenter_dihedralFour`: Itô's theorem and concrete
  $D_4$ witnesses.
-/

public section

open CategoryTheory TensorProduct
open scoped commutatorElement

universe u v w

/-! ### Complex Character Center Locus -/

namespace Representation

section CharCenterSet

/-- For a complex-valued function `χ : G → ℂ` on a group (or monoid with `1`), the **complex
character center locus** `{g : G | ‖χ g‖ = ‖χ 1‖}` is the subset where `‖χ‖` attains its value at
`1`. -/
def charCenterSet {G : Type v} [One G] (χ : G → ℂ) : Set G :=
  {g : G | ‖χ g‖ = ‖χ 1‖}

/-- Explicit set equality for `Representation.charCenterSet`. -/
theorem charCenterSet_def {G : Type v} [One G] (χ : G → ℂ) :
    charCenterSet χ = {g : G | ‖χ g‖ = ‖χ 1‖} :=
  (rfl)

/-- An element `g` lies in `charCenterSet χ` if and only if `‖χ g‖ = ‖χ 1‖`. -/
@[simp, grind =]
theorem mem_charCenterSet_iff {G : Type v} [One G] {χ : G → ℂ} {g : G} :
    g ∈ charCenterSet χ ↔ ‖χ g‖ = ‖χ 1‖ :=
  (Iff.rfl)

end CharCenterSet

/-! ### Central Quotients, Schur's Center Equality, and Integral-Domain Cyclic Quotients -/

section StructureCommSemiring

variable {R : Type u} {G : Type v} {V : Type w}
  [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]

/-- Every commutator of `G` with `ρ.scalarCenter` lies in `ρ.ker`, i.e.,
`⁅(⊤ : Subgroup G), ρ.scalarCenter⁆ ≤ ρ.ker`. -/
theorem commutator_top_scalarCenter_le_ker (ρ : Representation R G V) :
    ⁅(⊤ : Subgroup G), ρ.scalarCenter⁆ ≤ ρ.ker := by
  rw [Subgroup.commutator_le]
  rintro x - g hg
  have hmem := ρ.commutatorElement_mem_ker_of_mem_scalarCenter hg x
  have heq : ⁅x, g⁆ = (g * x * g⁻¹ * x⁻¹)⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [heq]
  exact inv_mem hmem

/-- Passing to the quotient by `ρ.ker`, the image of `ρ.scalarCenter` lies in the center of
`G ⧸ ρ.ker`. -/
theorem map_mk_scalarCenter_le_center (ρ : Representation R G V) :
    ρ.scalarCenter.map (QuotientGroup.mk' ρ.ker) ≤ Subgroup.center (G ⧸ ρ.ker) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ρ.ker q
  rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have hcomm : ⁅x⁻¹, g⁻¹⁆ ∈ ρ.ker :=
    ρ.commutator_top_scalarCenter_le_ker
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (inv_mem hg))
  have heq : (x * g)⁻¹ * (g * x) = (⁅x⁻¹, g⁻¹⁆)⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [heq]
  exact inv_mem hcomm

/-- If `ρ` is faithful (`ρ.ker = ⊥`), then its scalar center lies in the center of `G`. -/
theorem scalarCenter_le_center_of_ker_eq_bot {ρ : Representation R G V} (hker : ρ.ker = ⊥) :
    ρ.scalarCenter ≤ Subgroup.center G := by
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro x
  have hcomm : ⁅x, g⁆ ∈ ρ.ker :=
    ρ.commutator_top_scalarCenter_le_ker
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hg)
  rw [hker, Subgroup.mem_bot, commutatorElement_def] at hcomm
  exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using hcomm)

end StructureCommSemiring

section SchurCenter

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- For a faithful finite-dimensional irreducible representation `ρ` over an algebraically closed
field `k`, the scalar center equals the center of `G`. -/
theorem scalarCenter_eq_center_of_ker_eq_bot {ρ : Representation k G V} [ρ.IsIrreducible]
    (hker : ρ.ker = ⊥) :
    ρ.scalarCenter = Subgroup.center G :=
  le_antisymm (scalarCenter_le_center_of_ker_eq_bot hker) (center_le_scalarCenter ρ)

end SchurCenter

section DomainScalarCenterHom

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [IsDomain R] [Group G]
  [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V] [Nontrivial V]

private lemma unit_eq_of_smul_one_eq {c d : Rˣ}
    (h : (c : R) • (1 : Module.End R V) = (d : R) • (1 : Module.End R V)) : c = d := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv : (c : R) • v₀ = (d : R) • v₀ := by
    simpa using LinearMap.congr_fun h v₀
  exact Units.ext (smul_left_injective R hv₀ hv)

/-- On a nontrivial torsion-free module `V` over an integral domain `R`, every `g ∈ ρ.scalarCenter`
acts on `V` by a **unique** unit `c : Rˣ`. -/
theorem existsUnique_unit_apply_eq_smul (ρ : Representation R G V) {g : G}
    (hg : g ∈ ρ.scalarCenter) :
    ∃! c : Rˣ, ρ g = (c : R) • (1 : Module.End R V) := by
  obtain ⟨c, hc⟩ := mem_scalarCenter_iff.mp hg
  exact ⟨c, hc, fun d hd ↦ unit_eq_of_smul_one_eq (hd.symm.trans hc)⟩

/-- The **integral-domain scalar character homomorphism** `ω_ρ : ρ.scalarCenter →* Rˣ` sending each
`g ∈ ρ.scalarCenter` to the unique unit scalar by which `ρ g` acts on a nontrivial torsion-free
module `V` over an integral domain `R`. -/
noncomputable def domainScalarCenterHom (ρ : Representation R G V) : ρ.scalarCenter →* Rˣ where
  toFun g := Classical.choose (mem_scalarCenter_iff.mp g.2)
  map_one' := unit_eq_of_smul_one_eq (V := V) <| by
    have h1 := Classical.choose_spec (mem_scalarCenter_iff.mp ρ.scalarCenter.one_mem)
    simpa using h1.symm
  map_mul' x y := unit_eq_of_smul_one_eq (V := V) <| by
    set cxy : Rˣ := Classical.choose (mem_scalarCenter_iff.mp (x * y).2)
    set cx : Rˣ := Classical.choose (mem_scalarCenter_iff.mp x.2)
    set cy : Rˣ := Classical.choose (mem_scalarCenter_iff.mp y.2)
    have hxy : ρ (x * y).1 = (cxy : R) • (1 : Module.End R V) :=
      Classical.choose_spec (mem_scalarCenter_iff.mp (x * y).2)
    have hx : ρ x.1 = (cx : R) • (1 : Module.End R V) :=
      Classical.choose_spec (mem_scalarCenter_iff.mp x.2)
    have hy : ρ y.1 = (cy : R) • (1 : Module.End R V) :=
      Classical.choose_spec (mem_scalarCenter_iff.mp y.2)
    calc
      (cxy : R) • (1 : Module.End R V) = ρ (x * y).1 := hxy.symm
      _ = ρ x.1 * ρ y.1 := map_mul ρ x.1 y.1
      _ = ((cx * cy : Rˣ) : R) • (1 : Module.End R V) := by
        rw [hx, hy, Units.val_mul, mul_smul, smul_mul_assoc, one_mul]

/-- Every element of `ρ.scalarCenter` acts on `V` as scalar multiplication by
`ρ.domainScalarCenterHom g`. -/
@[grind =]
theorem domainScalarCenter_apply_eq_smul (ρ : Representation R G V) (g : ρ.scalarCenter) :
    ρ g.1 = (ρ.domainScalarCenterHom g : R) • (1 : Module.End R V) :=
  Classical.choose_spec (mem_scalarCenter_iff.mp g.2)

/-- Uniqueness elimination for `Representation.domainScalarCenterHom`: if `ρ g = c • 1`, then
`ρ.domainScalarCenterHom g = c`. -/
theorem domainScalarCenterHom_eq_of_apply_eq_smul (ρ : Representation R G V) (g : ρ.scalarCenter)
    {c : Rˣ} (hc : ρ g.1 = (c : R) • (1 : Module.End R V)) :
    ρ.domainScalarCenterHom g = c :=
  unit_eq_of_smul_one_eq ((ρ.domainScalarCenter_apply_eq_smul g).symm.trans hc)

/-- The kernel of `ρ.domainScalarCenterHom` is `ρ.ker` pulled back to `ρ.scalarCenter`. -/
theorem ker_domainScalarCenterHom (ρ : Representation R G V) :
    ρ.domainScalarCenterHom.ker = ρ.ker.subgroupOf ρ.scalarCenter := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker,
    ρ.domainScalarCenter_apply_eq_smul g]
  constructor
  · intro h
    rw [h, Units.val_one, one_smul]
  · intro h
    exact unit_eq_of_smul_one_eq (V := V) (by simpa using h)

/-- The quotient group homomorphism `(ρ.scalarCenter ⧸ ρ.ker.subgroupOf ρ.scalarCenter) →* Rˣ`
induced by `ρ.domainScalarCenterHom` over an integral domain `R`. -/
noncomputable def quotientScalarCenterHom (ρ : Representation R G V) :
    (ρ.scalarCenter ⧸ ρ.ker.subgroupOf ρ.scalarCenter) →* Rˣ :=
  QuotientGroup.lift (ρ.ker.subgroupOf ρ.scalarCenter) ρ.domainScalarCenterHom
    ρ.ker_domainScalarCenterHom.ge

/-- Explicit characterization of `Representation.quotientScalarCenterHom` via `QuotientGroup.lift`.
-/
theorem quotientScalarCenterHom_def (ρ : Representation R G V) :
    ρ.quotientScalarCenterHom =
      QuotientGroup.lift (ρ.ker.subgroupOf ρ.scalarCenter) ρ.domainScalarCenterHom
        ρ.ker_domainScalarCenterHom.ge :=
  (rfl)

/-- Evaluating `ρ.quotientScalarCenterHom` on a coset `QuotientGroup.mk g` returns
`ρ.domainScalarCenterHom g`. -/
@[simp, grind =]
theorem quotientScalarCenterHom_mk (ρ : Representation R G V) (g : ρ.scalarCenter) :
    ρ.quotientScalarCenterHom (QuotientGroup.mk g) = ρ.domainScalarCenterHom g :=
  (rfl)

/-- The descended homomorphism `ρ.quotientScalarCenterHom` into `Rˣ` is injective. -/
theorem quotientScalarCenterHom_injective (ρ : Representation R G V) :
    Function.Injective ρ.quotientScalarCenterHom := by
  rw [quotientScalarCenterHom_def, QuotientGroup.injective_lift_iff, ker_domainScalarCenterHom]

/-- Whenever the central quotient `ρ.scalarCenter ⧸ ρ.ker.subgroupOf ρ.scalarCenter` is finite (in
particular, whenever `G` is finite), it is a **cyclic group**. -/
theorem isCyclic_quotient_scalarCenter (ρ : Representation R G V)
    [Finite (ρ.scalarCenter ⧸ ρ.ker.subgroupOf ρ.scalarCenter)] :
    IsCyclic (ρ.scalarCenter ⧸ ρ.ker.subgroupOf ρ.scalarCenter) := by
  let φ : (ρ.scalarCenter ⧸ ρ.ker.subgroupOf ρ.scalarCenter) →* FractionRing R :=
    (algebraMap R (FractionRing R)).toMonoidHom.comp
      ((Units.coeHom R).comp ρ.quotientScalarCenterHom)
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective R (FractionRing R)).comp
      (Units.val_injective.comp ρ.quotientScalarCenterHom_injective)
  exact isCyclic_of_injective_ringHom φ hφ

end DomainScalarCenterHom

section DomainScalarCenterHomField

/-- Over a field `k`, `domainScalarCenterHom` agrees with `scalarCenterHom`. -/
@[simp, grind =]
theorem domainScalarCenterHom_eq_scalarCenterHom {k : Type u} {G : Type v} {V : Type w}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [Nontrivial V]
    (ρ : Representation k G V) :
    ρ.domainScalarCenterHom = ρ.scalarCenterHom := by
  ext g
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have h1 := LinearMap.congr_fun (ρ.domainScalarCenter_apply_eq_smul g) v₀
  have h2 := LinearMap.congr_fun (ρ.apply_coe_eq_scalarCenterHom_smul g) v₀
  exact smul_left_injective k hv₀ (by simpa using h1.symm.trans h2)

end DomainScalarCenterHomField

section FaithfulCyclicCenter

/-- If a group `G` with finite center admits a faithful finite-dimensional irreducible
representation over an algebraically closed field `k` (in particular, for any finite group `G`),
then the center `Subgroup.center G` is cyclic. -/
theorem isCyclic_center_of_faithful_isIrreducible {k : Type u} {G : Type v} {V : Type w}
    [Field k] [IsAlgClosed k] [Group G] [Finite (Subgroup.center G)] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [hρ : ρ.IsIrreducible]
    (hker : ρ.ker = ⊥) :
    IsCyclic (Subgroup.center G) := by
  have : Nontrivial V := hρ.nontrivial
  have hZeq : ρ.scalarCenter = Subgroup.center G := scalarCenter_eq_center_of_ker_eq_bot hker
  let eqvZ : Subgroup.center G ≃* ρ.scalarCenter := MulEquiv.subgroupCongr hZeq.symm
  let φ : Subgroup.center G →* k :=
    (Units.coeHom k).comp (ρ.scalarCenterHom.comp eqvZ.toMonoidHom)
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro z hz
    have hunit : ρ.scalarCenterHom (eqvZ z) = 1 := Units.ext hz
    have hmem : eqvZ z ∈ ρ.scalarCenterHom.ker := MonoidHom.mem_ker.mpr hunit
    rw [ker_scalarCenterHom, Subgroup.mem_comap, Subgroup.coe_subtype, hker,
      Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  exact isCyclic_of_injective_ringHom φ hφ

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` is non-cyclic and abelian, and therefore
admits **no** faithful finite-dimensional irreducible representation over any algebraically closed
field `k`. -/
theorem not_exists_faithful_isIrreducible_kleinFour (k : Type u) [Field k] [IsAlgClosed k] :
    ¬ ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
      (ρ : Representation k (Multiplicative (ZMod 2 × ZMod 2)) V),
      ρ.IsIrreducible ∧ ρ.ker = ⊥ := by
  rintro ⟨V, _, _, _, ρ, hρ, hker⟩
  have hcyc : IsCyclic (Subgroup.center (Multiplicative (ZMod 2 × ZMod 2))) :=
    @isCyclic_center_of_faithful_isIrreducible k (Multiplicative (ZMod 2 × ZMod 2)) V _ _ _
      inferInstance _ _ _ ρ hρ hker
  have hcent_top : Subgroup.center (Multiplicative (ZMod 2 × ZMod 2)) = ⊤ :=
    Subgroup.center_eq_top
  let eqvTop : Subgroup.center (Multiplicative (ZMod 2 × ZMod 2)) ≃*
      Multiplicative (ZMod 2 × ZMod 2) :=
    (MulEquiv.subgroupCongr hcent_top).trans Subgroup.topEquiv
  have hcycG : IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) :=
    isCyclic_of_surjective eqvTop eqvTop.surjective
  obtain ⟨g, hg⟩ := hcycG
  have hpow : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
  have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) (hpow g)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hcard : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) ≤ 2 := by
    rw [← Nat.card_eq_fintype_card,
      ← Subgroup.card_top (G := Multiplicative (ZMod 2 × ZMod 2)), ← htop, Nat.card_zpowers]
    exact hord
  have h4 : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
  omega

end FaithfulCyclicCenter

/-! ### Complex Character Center Equality and Determinant Norm Bound -/

section Complex

variable {G : Type v} {V : Type w} [Group G] [AddCommGroup V] [Module ℂ V]

/-- For any complex representation `ρ` and any element `g : G` of finite order, the determinant of
`ρ g` has complex norm `1`. -/
theorem norm_det_apply_eq_one (ρ : Representation ℂ G V) {g : G} (hg : IsOfFinOrder g) :
    ‖(LinearMap.det (ρ g) : ℂ)‖ = 1 := by
  have hn : orderOf g ≠ 0 := hg.orderOf_pos.ne'
  have hpow : (LinearMap.det (ρ g) : ℂ) ^ orderOf g = 1 := by
    rw [← map_pow LinearMap.det, ← map_pow, pow_orderOf_eq_one, map_one, map_one LinearMap.det]
  exact Complex.norm_eq_one_of_pow_eq_one hpow hn

section FiniteDimensionalComplex

variable [FiniteDimensional ℂ V]

/-- Pointwise complex character center characterization for an element `g` of finite order:
`g ∈ ρ.scalarCenter` if and only if `‖ρ.character g‖ = ‖ρ.character 1‖`. -/
theorem mem_scalarCenter_iff_mem_charCenterSet_of_isOfFinOrder (ρ : Representation ℂ G V)
    {g : G} (hg : IsOfFinOrder g) :
    g ∈ ρ.scalarCenter ↔ g ∈ charCenterSet ρ.character := by
  rw [mem_charCenterSet_iff]
  exact ρ.mem_scalarCenter_iff_norm_char_eq_norm_char_one hg

/-- For a finite-dimensional complex representation `ρ` of a torsion group `G` (in particular, of
any finite group), the scalar center `ρ.scalarCenter` coincides unconditionally as a subset of `G`
with the character center locus `charCenterSet ρ.character = {g | ‖χ_ρ(g)‖ = ‖χ_ρ(1)‖}`. -/
theorem coe_scalarCenter_eq_charCenterSet (ρ : Representation ℂ G V) (hG : IsMulTorsion G) :
    (ρ.scalarCenter : Set G) = charCenterSet ρ.character :=
  Set.ext fun g ↦ ρ.mem_scalarCenter_iff_mem_charCenterSet_of_isOfFinOrder (hG g)

/-- For a finite-dimensional complex representation `ρ`, an element `g` of finite order belongs to
`ρ.scalarCenter` if and only if `(‖ρ.character g‖ : ℂ) = ρ.character 1` (since `ρ.character 1` is
always the non-negative real integer `Module.finrank ℂ V`). -/
theorem mem_scalarCenter_iff_norm_char_eq_char_one (ρ : Representation ℂ G V)
    {g : G} (hg : IsOfFinOrder g) :
    g ∈ ρ.scalarCenter ↔ (‖ρ.character g‖ : ℂ) = ρ.character 1 := by
  rw [ρ.mem_scalarCenter_iff_mem_charCenterSet_of_isOfFinOrder hg, mem_charCenterSet_iff,
    char_one, Complex.norm_natCast]
  exact ⟨fun h ↦ by rw [h]; simp, fun h ↦ by exact_mod_cast h⟩

/-- Two finite-dimensional complex representations of a torsion group `G` with the same character
have the same scalar center. -/
theorem scalarCenter_eq_of_char_eq {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hG : IsMulTorsion G) {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hchar : ρ.character = σ.character) :
    ρ.scalarCenter = σ.scalarCenter :=
  SetLike.ext' <| by
    rw [ρ.coe_scalarCenter_eq_charCenterSet hG, σ.coe_scalarCenter_eq_charCenterSet hG, hchar]

end FiniteDimensionalComplex

end Complex

end Representation

/-! ### Schur's Central Index Divisibility and Itô's Abelian Normal Subgroup Theorem -/

private lemma nat_dvd_of_pow_dvd_pow_mul {d a c : ℕ} (hc : c ≠ 0)
    (h : ∀ m : ℕ, 0 < m → d ^ m ∣ a ^ m * c) : d ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero d
  · have hd : d ≠ 0 := by
      intro hd0
      have h1 := h 1 Nat.one_pos
      rw [hd0, zero_pow one_ne_zero, zero_dvd_iff] at h1
      exact mul_ne_zero (pow_ne_zero 1 ha) hc h1
    rw [← Nat.factorization_le_iff_dvd hd ha]
    intro p
    by_contra hp
    push Not at hp
    set m := c.factorization p + 1
    have hm := h m (Nat.succ_pos _)
    have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero m hd)
      (mul_ne_zero (pow_ne_zero m ha) hc)).mpr hm p
    rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero m ha) hc,
      Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hfac
    have hdiff : 1 ≤ d.factorization p - a.factorization p := by omega
    have hmul : m * 1 ≤ m * d.factorization p - m * a.factorization p := by
      rw [← Nat.mul_sub]
      exact Nat.mul_le_mul_left m hdiff
    omega

namespace FDRep

section SchurAndIto

variable {k : Type u} [Field k] [IsAlgClosed k]

private theorem schur_pow_dvd_aux {G : Type v} [Group G] [Finite G]
    (W : FDRep k G) [Simple W] {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G)
    (ω : Z →* kˣ) (hω : ∀ z : Z, W.ρ z.1 = (ω z : k) • (1 : Module.End k W)) :
    ∀ m : ℕ, ∃ (Gm : Type v) (_ : Group Gm) (_ : Finite Gm) (Zm : Subgroup Gm)
      (Wm : FDRep k Gm) (ωm : Zm →* kˣ),
      Module.finrank k Wm = (Module.finrank k W) ^ m ∧
      _root_.Representation.IsIrreducible Wm.ρ ∧
      Zm ≤ Subgroup.center Gm ∧
      Zm.index = Z.index ^ m ∧
      ωm.range ≤ ω.range ∧
      ∀ x : Zm, Wm.ρ x.1 = (ωm x : k) • (1 : Module.End k Wm)
  | 0 =>
    ⟨ULift.{v} PUnit, inferInstance, inferInstance, ⊤,
      FDRep.of (_root_.Representation.trivial k (ULift.{v} PUnit) k), 1,
      by change Module.finrank k k = _; rw [pow_zero, Module.finrank_self],
      by change _root_.Representation.IsIrreducible (_root_.Representation.trivial k _ k);
         infer_instance,
      fun _ _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦ Subsingleton.elim _ _,
      by rw [pow_zero]; exact Subgroup.index_top,
      by rintro _ ⟨_, rfl⟩; exact ω.range.one_mem,
      fun x ↦ LinearMap.ext fun c ↦ by
        change _root_.Representation.trivial k (ULift.{v} PUnit) k x.1 c = ((1 : kˣ) : k) • c
        simp⟩
  | m + 1 => by
    obtain ⟨Gm, _, _, Zm, Wm, ωm, hdim, hirr, hcent, hidx, hrange, hact⟩ :=
      schur_pow_dvd_aux W hZ ω hω m
    let Zm' : Subgroup (G × Gm) := Z.prod Zm
    let Wm' : FDRep k (G × Gm) := FDRep.of (_root_.Representation.externalTensor W.ρ Wm.ρ)
    let ωm' : Zm' →* kˣ :=
      { toFun := fun x ↦ ω ⟨x.1.1, x.2.1⟩ * ωm ⟨x.1.2, x.2.2⟩
        map_one' := by
          have h1 : (⟨(1 : G), Z.one_mem⟩ : Z) = 1 := rfl
          have h2 : (⟨(1 : Gm), Zm.one_mem⟩ : Zm) = 1 := rfl
          change ω ⟨(1 : G), _⟩ * ωm ⟨(1 : Gm), _⟩ = 1
          rw [h1, h2, map_one, map_one, one_mul]
        map_mul' := fun x y ↦ by
          have h1 : (⟨(x * y).1.1, (x * y).2.1⟩ : Z) = ⟨x.1.1, x.2.1⟩ * ⟨y.1.1, y.2.1⟩ := rfl
          have h2 : (⟨(x * y).1.2, (x * y).2.2⟩ : Zm) = ⟨x.1.2, x.2.2⟩ * ⟨y.1.2, y.2.2⟩ := rfl
          rw [h1, h2, map_mul, map_mul]
          ac_rfl }
    refine ⟨G × Gm, inferInstance, inferInstance, Zm', Wm', ωm', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Module.finrank k (W ⊗[k] Wm) = _
      rw [Module.finrank_tensorProduct, hdim, pow_succ']
    · change _root_.Representation.IsIrreducible (_root_.Representation.externalTensor W.ρ Wm.ρ)
      exact _root_.Representation.isIrreducible_externalTensor W.ρ Wm.ρ
        (FDRep.isIrreducible_of_simple W) hirr
    · rintro ⟨g, x⟩ ⟨hg, hx⟩
      rw [Subgroup.mem_center_iff]
      rintro ⟨g', x'⟩
      exact Prod.ext ((Subgroup.mem_center_iff.mp (hZ hg)) g')
        ((Subgroup.mem_center_iff.mp (hcent hx)) x')
    · rw [Subgroup.index_prod, hidx, pow_succ']
    · rintro _ ⟨x, rfl⟩
      exact ω.range.mul_mem ⟨⟨x.1.1, x.2.1⟩, rfl⟩ (hrange ⟨⟨x.1.2, x.2.2⟩, rfl⟩)
    · intro x
      have hWm' : Wm'.ρ x.1 = TensorProduct.map (W.ρ x.1.1) (Wm.ρ x.1.2) :=
        _root_.Representation.externalTensor_apply W.ρ Wm.ρ x.1
      have hωm' : ωm' x = ω ⟨x.1.1, x.2.1⟩ * ωm ⟨x.1.2, x.2.2⟩ := rfl
      change Wm'.ρ x.1 = ((ωm' x : k) • (1 : Module.End k (W ⊗[k] Wm)))
      rw [hWm', hωm', hω ⟨x.1.1, x.2.1⟩, hact ⟨x.1.2, x.2.2⟩]
      refine TensorProduct.ext' fun v w ↦ ?_
      simp [TensorProduct.smul_tmul', smul_smul, mul_comm]

section CharZero

variable [CharZero k]

private theorem schur_pow_dvd {G : Type v} [Group G] [Finite G]
    (W : FDRep k G) [Simple W] {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G)
    (ω : Z →* kˣ) (hω : ∀ z : Z, W.ρ z.1 = (ω z : k) • (1 : Module.End k W)) (m : ℕ) :
    (Module.finrank k W) ^ m ∣ Z.index ^ m * Nat.card Z := by
  obtain ⟨Gm, _, _, Zm, Wm, ωm, hdim, hirr, hcent, hidx, hrange, hact⟩ :=
    schur_pow_dvd_aux W hZ ω hω m
  let Hm : Subgroup Gm := ωm.ker.map Zm.subtype
  have hHm_le : Hm ≤ Zm := Subgroup.map_subtype_le ωm.ker
  have hHm_norm : Hm.Normal := Subgroup.normal_of_le_center (hHm_le.trans hcent)
  have hHm_ker : Hm ≤ MonoidHom.ker Wm.ρ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker]
    change Wm.ρ x.1 = 1
    rw [hact x, MonoidHom.mem_ker.mp hx, Units.val_one, one_smul]
  have hTriv : _root_.Representation.IsTrivial (Wm.ρ.comp Hm.subtype) :=
    ⟨fun x ↦ MonoidHom.mem_ker.mp (hHm_ker x.2)⟩
  let ρbar := _root_.Representation.ofQuotient Wm.ρ Hm
  have hIrr : ρbar.IsIrreducible := by
    have hcomp := _root_.Representation.ofQuotient_comp_mk' Wm.ρ Hm
    rwa [← hcomp, MonoidHom.isIrreducible_comp_surjective_iff _ (QuotientGroup.mk'_surjective Hm)]
      at hirr
  have hdvd1 : Module.finrank k Wm ∣ Nat.card (Gm ⧸ Hm) :=
    _root_.Representation.finrank_dvd_card ρbar
  rw [hdim, ← Subgroup.index_eq_card, ← Subgroup.relIndex_mul_index hHm_le, hidx, mul_comm]
    at hdvd1
  have hsub : Hm.subgroupOf Zm = ωm.ker :=
    Subgroup.comap_map_eq_self_of_injective Zm.subtype_injective ωm.ker
  have hrel : Hm.relIndex Zm = Nat.card ωm.range := by
    rw [Subgroup.relIndex, hsub, Subgroup.index_ker]
  have hfin_range : Finite ω.range := Set.finite_range ω
  have hdvd_range : Nat.card ωm.range ∣ Nat.card ω.range :=
    Subgroup.card_dvd_of_le hrange
  have hdvd_Z : Nat.card ω.range ∣ Nat.card Z := by
    rw [← Subgroup.index_ker]
    exact Subgroup.index_dvd_card ω.ker
  exact hdvd1.trans (mul_dvd_mul_left (Z.index ^ m)
    (hrel.symm ▸ (hdvd_range.trans hdvd_Z)))

/-- **Schur's Central Index Divisibility Theorem** (`FDRep` form): over an algebraically closed
field `k` of characteristic zero, the dimension of a simple representation `W : FDRep k G` of a
finite group `G` divides the index `[G : Z]` of every central subgroup `Z ≤ Subgroup.center G`. -/
theorem finrank_dvd_index_of_le_center {G : Type v} [Group G] [Finite G]
    (W : FDRep k G) [Simple W] {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) :
    Module.finrank k W ∣ Z.index := by
  have hW : _root_.Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  have hZ_sc : Z ≤ _root_.Representation.scalarCenter W.ρ :=
    hZ.trans (_root_.Representation.center_le_scalarCenter W.ρ)
  let ω : Z →* kˣ := (_root_.Representation.scalarCenterHom W.ρ).comp (Subgroup.inclusion hZ_sc)
  have hω : ∀ z : Z, W.ρ z.1 = (ω z : k) • (1 : Module.End k W) :=
    fun z ↦ _root_.Representation.apply_coe_eq_scalarCenterHom_smul W.ρ (Subgroup.inclusion hZ_sc z)
  exact nat_dvd_of_pow_dvd_pow_mul Nat.card_pos.ne' fun m _ ↦ schur_pow_dvd W hZ ω hω m

/-- **Schur's Central Index Theorem** (`FDRep` center specialization): over an algebraically closed
field `k` of characteristic zero, `Module.finrank k W` divides `(Subgroup.center G).index` for every
simple `W : FDRep k G` of a finite group `G`. -/
theorem finrank_dvd_index_center {G : Type v} [Group G] [Finite G] (W : FDRep k G) [Simple W] :
    Module.finrank k W ∣ (Subgroup.center G).index :=
  W.finrank_dvd_index_of_le_center le_rfl

/-- **Schur's Projective Central Index Theorem** (`FDRep` scalar-center form): over an algebraically
closed field `k` of characteristic zero, `Module.finrank k W` divides `W.scalarCenter.index` for
every simple `W : FDRep k G` of a finite group `G`. -/
theorem finrank_dvd_index_scalarCenter {G : Type v} [Group G] [Finite G]
    (W : FDRep k G) [Simple W] :
    Module.finrank k W ∣ W.scalarCenter.index := by
  have hW : _root_.Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  let K : Subgroup G := MonoidHom.ker W.ρ
  let ρbar := _root_.Representation.ofQuotient W.ρ K
  have hcomp := _root_.Representation.ofQuotient_comp_mk' W.ρ K
  have hIrr : ρbar.IsIrreducible := by
    rwa [← hcomp,
      MonoidHom.isIrreducible_comp_surjective_iff _ (QuotientGroup.mk'_surjective K)] at hW
  let Wbar : FDRep k (G ⧸ K) := FDRep.of ρbar
  have hWbar_irr : _root_.Representation.IsIrreducible Wbar.ρ := hIrr
  let _ : Simple Wbar := FDRep.simple_of_isIrreducible Wbar
  set Zbar : Subgroup (G ⧸ K) := W.scalarCenter.map (QuotientGroup.mk' K)
  have hZbar_cent : Zbar ≤ Subgroup.center (G ⧸ K) := by
    rw [show Zbar = (_root_.Representation.scalarCenter W.ρ).map (QuotientGroup.mk' K) by
      rw [← W.scalarCenter_def]]
    exact _root_.Representation.map_mk_scalarCenter_le_center W.ρ
  have hdvd : Module.finrank k Wbar ∣ Zbar.index :=
    Wbar.finrank_dvd_index_of_le_center hZbar_cent
  have hidx : Zbar.index = W.scalarCenter.index := by
    refine Subgroup.index_map_eq W.scalarCenter (QuotientGroup.mk'_surjective K) ?_
    rw [QuotientGroup.ker_mk', W.scalarCenter_def]
    exact _root_.Representation.ker_le_scalarCenter W.ρ
  have hdim : Module.finrank k Wbar = Module.finrank k W := rfl
  rwa [hdim, hidx] at hdvd

private theorem ito_same_univ (n : ℕ) :
    ∀ {G : Type u} [Group G] [Finite G], Nat.card G = n →
      ∀ (W : FDRep k G) [Simple W] (A : Subgroup G) [A.Normal] [IsMulCommutative A],
        Module.finrank k W ∣ A.index := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn W _ A _ _
    have hW : _root_.Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
    have : Nontrivial W := hW.nontrivial
    obtain ⟨σ, hσ⟩ := _root_.Representation.exists_isAtom (W.ρ.comp A.subtype)
    let U : FDRep k A := FDRep.of σ.toRepresentation
    have hU_irr : _root_.Representation.IsIrreducible U.ρ :=
      _root_.Representation.isIrreducible_toRepresentation_of_isAtom hσ
    let _ : Simple U := FDRep.simple_of_isIrreducible U
    by_cases hT : TauCeti.inertia U = ⊤
    · have hA_sc : A ≤ W.scalarCenter := by
        intro a ha
        rw [W.mem_scalarCenter_iff]
        have hA_comm : ∀ x y : A, Commute (W.ρ x) (W.ρ y) := fun x y ↦ by
          change W.ρ x.1 * W.ρ y.1 = W.ρ y.1 * W.ρ x.1
          rw [← map_mul, ← map_mul, setLike_mul_comm x.2 y.2]
        have hcomm_G : ∀ g : G, Commute (W.ρ a) (W.ρ g) :=
          fun g ↦ FDRep.commute_of_inertia_eq_top W hA_comm hσ hT ⟨a, ha⟩ g
        obtain ⟨c, hc⟩ := hW.exists_forall_apply_eq_smul (W.ρ a) fun g v ↦ by
          simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm_G g).eq v
        have hc0 : c ≠ 0 := by
          rintro rfl
          obtain ⟨v, hv⟩ := exists_ne (0 : W)
          have hv1 : W.ρ a⁻¹ (W.ρ a v) = v := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, _root_.one_apply_eq_self]
          rw [hc v, zero_smul, map_zero] at hv1
          exact hv hv1.symm
        exact ⟨Units.mk0 c hc0, LinearMap.ext hc⟩
      exact W.finrank_dvd_index_scalarCenter.trans (Subgroup.index_dvd_of_le hA_sc)
    · obtain ⟨S, hS_simple, -, ⟨e⟩⟩ :=
        FDRep.exists_simple_liesOver_inertia_nonempty_iso_indFDRep U W
          (FDRep.liesOver_of_ne_bot W A.subtype hσ.1)
      have hcard_lt : Nat.card (TauCeti.inertia U) < n :=
        hn ▸ (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hT)).trans_eq Subgroup.card_top
      let A_T : Subgroup (TauCeti.inertia U) := A.subgroupOf (TauCeti.inertia U)
      have hdvd_S : Module.finrank k S ∣ A_T.index :=
        @ih (Nat.card (TauCeti.inertia U)) hcard_lt (TauCeti.inertia U) _ _ rfl S hS_simple A_T
          inferInstance inferInstance
      have hdim_W : Module.finrank k W = (TauCeti.inertia U).index * Module.finrank k S := by
        rw [← (FDRep.isoToLinearEquiv e).finrank_eq, TauCeti.finrank_indFDRep]
      have hidx_A : (TauCeti.inertia U).index * A_T.index = A.index := by
        rw [mul_comm]
        exact Subgroup.relIndex_mul_index (TauCeti.le_inertia U)
      rw [hdim_W, ← hidx_A]
      exact mul_dvd_mul_left (TauCeti.inertia U).index hdvd_S

/-- **Itô's Theorem (1951)** (`FDRep` form): over an algebraically closed field `k` of
characteristic zero, for every finite group `G`, every abelian normal subgroup `A ◁ G`, and every
simple representation `W : FDRep k G`, the degree `Module.finrank k W` divides the index `A.index`.
-/
theorem finrank_dvd_index_of_normal_of_isMulCommutative {G : Type v} [Group G] [Finite G]
    (W : FDRep k G) [Simple W] (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    Module.finrank k W ∣ A.index := by
  let eqv : Shrink.{u} G ≃* G := Shrink.mulEquiv
  let W₀ : FDRep k (Shrink.{u} G) := (Action.res (FGModuleCat k) eqv.toMonoidHom).obj W
  have hW₀_irr : _root_.Representation.IsIrreducible W₀.ρ := by
    change _root_.Representation.IsIrreducible (W.ρ.comp eqv.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff eqv.toMonoidHom eqv.surjective]
    exact FDRep.isIrreducible_of_simple W
  let _ : Simple W₀ := FDRep.simple_of_isIrreducible W₀
  let A₀ : Subgroup (Shrink.{u} G) := A.comap eqv.toMonoidHom
  have hA₀_norm : A₀.Normal := Subgroup.Normal.comap ‹A.Normal› eqv.toMonoidHom
  have hA₀_comm : IsMulCommutative A₀ :=
    IsMulCommutative.of_setLike_mul_comm fun x hx y hy ↦
      eqv.injective (by
        rw [map_mul, map_mul]
        exact setLike_mul_comm (Subgroup.mem_comap.mp hx) (Subgroup.mem_comap.mp hy))
  have hdvd₀ : Module.finrank k W₀ ∣ A₀.index :=
    @ito_same_univ k _ _ _ (Nat.card (Shrink.{u} G)) (Shrink.{u} G) _ _ rfl W₀ _ A₀
      hA₀_norm hA₀_comm
  have hidx : A₀.index = A.index := Subgroup.index_comap_of_surjective A eqv.surjective
  have hdim : Module.finrank k W₀ = Module.finrank k W := rfl
  rwa [hdim, hidx] at hdvd₀

end CharZero

end SchurAndIto

/-! ### Concrete Witness on `DihedralGroup 4` -/

section DihedralWitness

/-- Concrete non-vacuity witness for Itô's theorem on the non-abelian group `DihedralGroup 4` of
order `8`: its `2`-dimensional simple complex representation induced from a faithful character of
the cyclic rotation subgroup `TauCeti.dihedralRotations 4` achieves equality `2 ∣ 2` with the
index `[D_4 : C_4] = 2`. -/
theorem finrank_dihedralFourTwoDim_dvd_index_rotations :
    let W := TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar)
    let A := TauCeti.dihedralRotations 4
    Simple W ∧ A.Normal ∧ IsMulCommutative A ∧
      Module.finrank ℂ W = 2 ∧ A.index = 2 ∧ Module.finrank ℂ W ∣ A.index := by
  let W := TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar)
  let _ : Simple W := TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar
  exact ⟨inferInstance, inferInstance, inferInstance,
    TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar,
    TauCeti.index_dihedralRotations 4,
    W.finrank_dvd_index_of_normal_of_isMulCommutative (TauCeti.dihedralRotations 4)⟩

/-- Non-triviality witness for `FDRep.scalarCenter` on `DihedralGroup 4`: for its `2`-dimensional
simple complex representation `W`, the central half-turn `DihedralGroup.r 2 ≠ 1` lies in
`W.scalarCenter`, while some group element lies outside `W.scalarCenter` (`W.scalarCenter ≠ ⊤`). -/
theorem exists_mem_and_exists_not_mem_scalarCenter_dihedralFour :
    let W := TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar)
    (DihedralGroup.r 2 ≠ (1 : DihedralGroup 4) ∧ DihedralGroup.r 2 ∈ W.scalarCenter) ∧
      ∃ g : DihedralGroup 4, g ∉ W.scalarCenter := by
  let W := TauCeti.indFDRep (FDRep.ofLinearCharacter TauCeti.dihedralGroupFourRotationChar)
  let _ : Simple W := TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · have : _root_.Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
    rw [W.scalarCenter_def]
    exact Representation.center_le_scalarCenter W.ρ
      (Subgroup.mem_center_iff.mpr (by decide))
  · by_contra htop
    push Not at htop
    have hidx1 : W.scalarCenter.index = 1 :=
      Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun g _ ↦ htop g)
    have hdvd := W.finrank_dvd_index_scalarCenter
    rw [TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar, hidx1] at hdvd
    omega

end DihedralWitness

end FDRep

namespace Representation

private lemma simple_ofShrink {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [hρ : ρ.IsIrreducible] :
    Simple (FDRep.ofShrink ρ) := by
  have hirr : IsIrreducible (FDRep.ofShrink ρ).ρ :=
    isIrreducible_of_linearEquiv (FDRep.ofShrinkEquiv ρ).symm.toLinearEquiv
      (fun g v ↦ IntertwiningMap.isIntertwining _ _
        (FDRep.ofShrinkEquiv ρ).symm.toIntertwiningMap g v) hρ
  exact FDRep.simple_of_isIrreducible (FDRep.ofShrink ρ)

section SchurAndItoUnbundled

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  [Group G] [Finite G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Schur's Central Index Divisibility Theorem** (unbundled `Representation` form): over an
algebraically closed field `k` of characteristic zero, `Module.finrank k V` divides `Z.index` for
every finite-dimensional irreducible `ρ : Representation k G V` of a finite group `G` and every
central subgroup `Z ≤ Subgroup.center G`. -/
theorem finrank_dvd_index_of_le_center (ρ : Representation k G V) [ρ.IsIrreducible]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) :
    Module.finrank k V ∣ Z.index := by
  let _ : Simple (FDRep.ofShrink ρ) := simple_ofShrink ρ
  rw [← FDRep.finrank_ofShrink ρ]
  exact (FDRep.ofShrink ρ).finrank_dvd_index_of_le_center hZ

/-- **Schur's Central Index Theorem** (unbundled center specialization): over an algebraically
closed field `k` of characteristic zero, `Module.finrank k V` divides `(Subgroup.center G).index`
for every finite-dimensional irreducible `ρ : Representation k G V` of a finite group `G`. -/
theorem finrank_dvd_index_center (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ∣ (Subgroup.center G).index :=
  ρ.finrank_dvd_index_of_le_center le_rfl

/-- **Schur's Projective Central Index Theorem** (unbundled scalar-center form): over an
algebraically closed field `k` of characteristic zero, `Module.finrank k V` divides
`ρ.scalarCenter.index` for every finite-dimensional irreducible `ρ : Representation k G V` of a
finite group `G`. -/
theorem finrank_dvd_index_scalarCenter (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k V ∣ ρ.scalarCenter.index := by
  let _ : Simple (FDRep.ofShrink ρ) := simple_ofShrink ρ
  have hsc : (FDRep.ofShrink ρ).scalarCenter = ρ.scalarCenter := by
    rw [FDRep.scalarCenter_def]
    exact scalarCenter_eq_of_equiv (FDRep.ofShrinkEquiv ρ)
  rw [← FDRep.finrank_ofShrink ρ, ← hsc]
  exact (FDRep.ofShrink ρ).finrank_dvd_index_scalarCenter

/-- **Itô's Theorem (1951)** (unbundled `Representation` form): over an algebraically closed field
`k` of characteristic zero, for every finite group `G`, every abelian normal subgroup `A ◁ G`, and
every finite-dimensional irreducible representation `ρ : Representation k G V`, the degree
`Module.finrank k V` divides `A.index`. -/
theorem finrank_dvd_index_of_normal_of_isMulCommutative (ρ : Representation k G V) [ρ.IsIrreducible]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    Module.finrank k V ∣ A.index := by
  let _ : Simple (FDRep.ofShrink ρ) := simple_ofShrink ρ
  rw [← FDRep.finrank_ofShrink ρ]
  exact (FDRep.ofShrink ρ).finrank_dvd_index_of_normal_of_isMulCommutative A

end SchurAndItoUnbundled

end Representation

end
