module

public import TauCeti.GroupTheory.GroupAlgGeom.Discrimination
public import TauCeti.GroupTheory.GroupAlgGeom.Domain
public import TauCeti.GroupTheory.GroupAlgGeom.EquationallyNoetherian

import TauCeti.GroupTheory.GroupAlgGeom.Separated

/-!
# Cartesian-Power Separation and Logical Quasivarieties over Groups

This module connects coefficient-preserving separation `TauCeti.GroupAlgGeom.IsSeparatedBy` in
algebraic geometry over a group `G` to subdirect embeddings into Cartesian powers, product
permanence of separation contrasted with the product obstruction to discrimination over
`G`-domains, Myasnikov–Remeslennikov's infinitary (`qω`) quasi-identity characterization via
positive diagrams, and the finitary quasi-identity characterization over equationally Noetherian
groups.

## Main declarations
- `PaperLib.GroupAlgGeom.GHom.pi`, `PaperLib.GroupAlgGeom.GHom.proj`,
  `PaperLib.GroupAlgGeom.GHom.piEquiv`: indexed product, coordinate projections, and the universal
  equivalence `(∀ i, GHom ιH (κ i)) ≃ GHom ιH (MonoidHom.pi κ)` for `G`-homomorphisms.
- `PaperLib.GroupAlgGeom.GHom.prod`, `PaperLib.GroupAlgGeom.GHom.fst`,
  `PaperLib.GroupAlgGeom.GHom.snd`, `PaperLib.GroupAlgGeom.GHom.prodEquiv`: binary product,
  coordinate projections, and the universal equivalence
  `(GHom ιH κ₁ × GHom ιH κ₂) ≃ GHom ιH (κ₁.prod κ₂)`.
- `PaperLib.GroupAlgGeom.evalPiGHom`, `PaperLib.GroupAlgGeom.ker_evalPiGHom`,
  `PaperLib.GroupAlgGeom.injective_evalPiGHom_iff`: the canonical diagonal evaluation
  `G`-homomorphism `K → H^{Hom_G(ιK, ιH)}`, its kernel formula, and its unconditional injectivity
  characterization of `IsSeparatedBy ιK ιH`.
- `PaperLib.GroupAlgGeom.isSeparatedBy_iff_exists_injective_pi`,
  `PaperLib.GroupAlgGeom.isSeparatedBy_iff_exists_injective_pi'`: Cartesian-power embedding
  characterizations of separation across arbitrary and shared universes.
- `PaperLib.GroupAlgGeom.IsSeparatedBy.self`, `PaperLib.GroupAlgGeom.IsSeparatedBy.pi`,
  `PaperLib.GroupAlgGeom.IsSeparatedBy.of_injective_pi`:
  reflexivity and product/subdirect-product permanence of separation.
- `PaperLib.GroupAlgGeom.not_isGDomain_pi`,
  `PaperLib.GroupAlgGeom.not_isDiscriminatedBy_prod_of_isGDomain`,
  `PaperLib.GroupAlgGeom.not_isDiscriminatedBy_pi_of_isGDomain`: nontrivial binary and indexed
  products fail to be `G`-domains and are never discriminated by a `G`-domain.
- `PaperLib.GroupAlgGeom.HoldsQuasiIdentity`,
  `PaperLib.GroupAlgGeom.holdsQuasiIdentity_iff_mem_Rad`,
  `PaperLib.GroupAlgGeom.IsSeparatedBy.rad_le`,
  `PaperLib.GroupAlgGeom.IsSeparatedBy.holdsQuasiIdentity`: satisfaction of universal Horn
  `G`-quasi-identities and transfer along separation.
- `PaperLib.GroupAlgGeom.diagramSystem`, `PaperLib.GroupAlgGeom.diagramHomEquiv`,
  `PaperLib.GroupAlgGeom.eval_diagramHomEquiv`: the positive diagram system
  `D(K, ιK) = ker(eval ιK id) ⊆ G[K]` and the canonical equivalence
  `GHom ιK ιH ≃ V ιH (diagramSystem ιK)`.
- `PaperLib.GroupAlgGeom.isSeparatedBy_iff_forall_Rad_le`,
  `PaperLib.GroupAlgGeom.isSeparatedBy_iff_forall_holdsQuasiIdentity`,
  `PaperLib.GroupAlgGeom.isSeparatedBy_iff_Rad_diagramSystem_le`,
  `PaperLib.GroupAlgGeom.isSeparatedBy_tfae`: Myasnikov–Remeslennikov `qω`-quasivariety theorem.
- `PaperLib.GroupAlgGeom.isSeparatedBy_iff_forall_finset_Rad_le`,
  `PaperLib.GroupAlgGeom.isSeparatedBy_iff_forall_finset_holdsQuasiIdentity`,
  `PaperLib.GroupAlgGeom.isSeparatedBy_iff_forall_nat_finset_Rad_le`: finitary `G`-quasivariety
  characterization of separation for finitely `G`-generated groups over equationally Noetherian
  targets.
- `PaperLib.GroupAlgGeom.freeGroup_fin_two_prod_separated_not_discriminated_one`,
  `PaperLib.GroupAlgGeom.freeGroup_fin_two_prod_separated_not_discriminated_id`,
  `PaperLib.GroupAlgGeom.zmod_two_not_isSeparatedBy_freeGroup_fin_two`: concrete witnesses over
  `FreeGroup (Fin 2)` separating `IsSeparatedBy` from `IsDiscriminatedBy` and witnessing failure of
  separation via the finitary quasi-identity `x ^ 2 = 1 → x = 1`.

## References
- Gilbert Baumslag, Alexei Myasnikov, and Vladimir Remeslennikov, *Algebraic Geometry over Groups
  I. Algebraic Sets and Ideal Theory*, J. Algebra **219** (1999), 16–79,
  doi:10.1006/jabr.1999.7881.
- Alexei G. Myasnikov and Vladimir N. Remeslennikov, *Algebraic Geometry over Groups II. Logical
  Foundations*, J. Algebra **234** (2000), 225–276, doi:10.1006/jabr.2000.8414.
- Paul Moritz Cohn, *Basic Algebra: Groups, Rings and Fields*, Springer, London (2003),
  doi:10.1007/978-0-85729-428-9.
- Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin (1977),
  ISBN 3540076425.
-/

public section

namespace PaperLib.GroupAlgGeom

open TauCeti.GroupAlgGeom Monoid.Coprod Subgroup

universe u v w

/-! ### Products and projections of `G`-homomorphisms -/

namespace GHom

section PiProd

variable {G H L K₁ K₂ ι : Type*} [Group G] [Group H] [Group L] [Group K₁] [Group K₂]
variable {K : ι → Type*} [∀ i, Group (K i)]
variable {ιH : G →* H} {ιL : G →* L} {κ₁ : G →* K₁} {κ₂ : G →* K₂} {κ : ∀ i, G →* K i}

/-- The `G`-homomorphism into an indexed product `∏ i, K i` induced by a family of
`G`-homomorphisms into the factors. -/
def pi (φ : ∀ i, GHom ιH (κ i)) : GHom ιH (MonoidHom.pi κ) where
  toMonoidHom := MonoidHom.pi fun i ↦ (φ i : H →* K i)
  map_coeff' g := funext fun i ↦ (φ i).map_coeff g

/-- Underlying monoid homomorphism of `GHom.pi φ`. -/
theorem pi_def (φ : ∀ i, GHom ιH (κ i)) :
    (pi φ : H →* ∀ i, K i) = MonoidHom.pi fun i ↦ (φ i : H →* K i) :=
  (rfl)

@[simp, grind =]
theorem pi_apply (φ : ∀ i, GHom ιH (κ i)) (h : H) (i : ι) :
    pi φ h i = φ i h :=
  (rfl)

@[simp]
theorem pi_comp (φ : ∀ i, GHom ιH (κ i)) (ψ : GHom ιL ιH) :
    (pi φ).comp ψ = pi fun i ↦ (φ i).comp ψ := by
  ext x
  simp

variable (κ) in
/-- Coordinate projection from an indexed product `∏ j, K j` onto its `i`-th factor as a
`G`-homomorphism. -/
def proj (i : ι) : GHom (MonoidHom.pi κ) (κ i) where
  toMonoidHom := Pi.evalMonoidHom K i
  map_coeff' _ := rfl

/-- Underlying monoid homomorphism of `GHom.proj κ i`. -/
theorem proj_def (κ : ∀ i, G →* K i) (i : ι) :
    (proj κ i : (∀ j, K j) →* K i) = Pi.evalMonoidHom K i :=
  (rfl)

@[simp, grind =]
theorem proj_apply (κ : ∀ i, G →* K i) (i : ι) (x : ∀ j, K j) :
    proj κ i x = x i :=
  (rfl)

@[simp, grind =]
theorem proj_comp_pi (φ : ∀ i, GHom ιH (κ i)) (i : ι) :
    (proj κ i).comp (pi φ) = φ i := by
  ext h
  simp

@[simp]
theorem pi_proj_comp (ψ : GHom ιH (MonoidHom.pi κ)) :
    pi (fun i ↦ (proj κ i).comp ψ) = ψ := by
  ext h
  simp

@[simp]
theorem pi_proj (κ : ∀ i, G →* K i) :
    pi (proj κ) = TauCeti.GroupAlgGeom.GHom.id (MonoidHom.pi κ) := by
  ext x
  simp

variable (ιH κ) in
/-- Universal mapping property of the indexed product of groups with coefficients: families of
`G`-homomorphisms into `(K i, κ i)` correspond bijectively to `G`-homomorphisms into
`(∏ i, K i, MonoidHom.pi κ)`. -/
def piEquiv : (∀ i, GHom ιH (κ i)) ≃ GHom ιH (MonoidHom.pi κ) where
  toFun := pi
  invFun ψ i := (proj κ i).comp ψ
  left_inv φ := funext (proj_comp_pi φ)
  right_inv := pi_proj_comp

@[simp, grind =]
theorem piEquiv_apply (φ : ∀ i, GHom ιH (κ i)) :
    piEquiv ιH κ φ = pi φ :=
  (rfl)

@[simp, grind =]
theorem piEquiv_symm_apply (ψ : GHom ιH (MonoidHom.pi κ)) (i : ι) :
    (piEquiv ιH κ).symm ψ i = (proj κ i).comp ψ :=
  (rfl)

/-- The `G`-homomorphism into a binary direct product `K₁ × K₂` induced by a pair of
`G`-homomorphisms. -/
def prod (φ₁ : GHom ιH κ₁) (φ₂ : GHom ιH κ₂) : GHom ιH (κ₁.prod κ₂) where
  toMonoidHom := (φ₁ : H →* K₁).prod (φ₂ : H →* K₂)
  map_coeff' g := Prod.ext (φ₁.map_coeff g) (φ₂.map_coeff g)

/-- Underlying monoid homomorphism of `GHom.prod φ₁ φ₂`. -/
theorem prod_def (φ₁ : GHom ιH κ₁) (φ₂ : GHom ιH κ₂) :
    (prod φ₁ φ₂ : H →* K₁ × K₂) = (φ₁ : H →* K₁).prod (φ₂ : H →* K₂) :=
  (rfl)

@[simp, grind =]
theorem prod_apply (φ₁ : GHom ιH κ₁) (φ₂ : GHom ιH κ₂) (h : H) :
    prod φ₁ φ₂ h = (φ₁ h, φ₂ h) :=
  (rfl)

@[simp]
theorem prod_comp (φ₁ : GHom ιH κ₁) (φ₂ : GHom ιH κ₂) (ψ : GHom ιL ιH) :
    (prod φ₁ φ₂).comp ψ = prod (φ₁.comp ψ) (φ₂.comp ψ) := by
  ext x <;> simp

variable (κ₁ κ₂) in
/-- First coordinate projection from `(K₁ × K₂, κ₁.prod κ₂)` to `(K₁, κ₁)` as a
`G`-homomorphism. -/
def fst : GHom (κ₁.prod κ₂) κ₁ where
  toMonoidHom := MonoidHom.fst K₁ K₂
  map_coeff' _ := rfl

/-- Underlying monoid homomorphism of `GHom.fst κ₁ κ₂`. -/
theorem fst_def (κ₁ : G →* K₁) (κ₂ : G →* K₂) :
    (fst κ₁ κ₂ : K₁ × K₂ →* K₁) = MonoidHom.fst K₁ K₂ :=
  (rfl)

@[simp, grind =]
theorem fst_apply (κ₁ : G →* K₁) (κ₂ : G →* K₂) (x : K₁ × K₂) :
    fst κ₁ κ₂ x = x.1 :=
  (rfl)

variable (κ₁ κ₂) in
/-- Second coordinate projection from `(K₁ × K₂, κ₁.prod κ₂)` to `(K₂, κ₂)` as a
`G`-homomorphism. -/
def snd : GHom (κ₁.prod κ₂) κ₂ where
  toMonoidHom := MonoidHom.snd K₁ K₂
  map_coeff' _ := rfl

/-- Underlying monoid homomorphism of `GHom.snd κ₁ κ₂`. -/
theorem snd_def (κ₁ : G →* K₁) (κ₂ : G →* K₂) :
    (snd κ₁ κ₂ : K₁ × K₂ →* K₂) = MonoidHom.snd K₁ K₂ :=
  (rfl)

@[simp, grind =]
theorem snd_apply (κ₁ : G →* K₁) (κ₂ : G →* K₂) (x : K₁ × K₂) :
    snd κ₁ κ₂ x = x.2 :=
  (rfl)

@[simp, grind =]
theorem fst_comp_prod (φ₁ : GHom ιH κ₁) (φ₂ : GHom ιH κ₂) :
    (fst κ₁ κ₂).comp (prod φ₁ φ₂) = φ₁ := by
  ext h
  simp

@[simp, grind =]
theorem snd_comp_prod (φ₁ : GHom ιH κ₁) (φ₂ : GHom ιH κ₂) :
    (snd κ₁ κ₂).comp (prod φ₁ φ₂) = φ₂ := by
  ext h
  simp

@[simp]
theorem prod_fst_snd_comp (ψ : GHom ιH (κ₁.prod κ₂)) :
    prod ((fst κ₁ κ₂).comp ψ) ((snd κ₁ κ₂).comp ψ) = ψ := by
  ext h <;> simp

@[simp]
theorem prod_fst_snd (κ₁ : G →* K₁) (κ₂ : G →* K₂) :
    prod (fst κ₁ κ₂) (snd κ₁ κ₂) = TauCeti.GroupAlgGeom.GHom.id (κ₁.prod κ₂) := by
  ext x <;> simp

variable (ιH κ₁ κ₂) in
/-- Universal mapping property of the binary direct product of groups with coefficients: pairs of
`G`-homomorphisms into `(K₁, κ₁)` and `(K₂, κ₂)` correspond bijectively to `G`-homomorphisms into
`(K₁ × K₂, κ₁.prod κ₂)`. -/
def prodEquiv : (GHom ιH κ₁ × GHom ιH κ₂) ≃ GHom ιH (κ₁.prod κ₂) where
  toFun p := prod p.1 p.2
  invFun ψ := ((fst κ₁ κ₂).comp ψ, (snd κ₁ κ₂).comp ψ)
  left_inv p := Prod.ext (fst_comp_prod p.1 p.2) (snd_comp_prod p.1 p.2)
  right_inv := prod_fst_snd_comp

@[simp, grind =]
theorem prodEquiv_apply (p : GHom ιH κ₁ × GHom ιH κ₂) :
    prodEquiv ιH κ₁ κ₂ p = prod p.1 p.2 :=
  (rfl)

@[simp, grind =]
theorem prodEquiv_symm_apply (ψ : GHom ιH (κ₁.prod κ₂)) :
    (prodEquiv ιH κ₁ κ₂).symm ψ = ((fst κ₁ κ₂).comp ψ, (snd κ₁ κ₂).comp ψ) :=
  (rfl)

end PiProd

end GHom

/-! ### Diagonal evaluation, product permanence, and Cartesian-power separation -/

section EvalPi

variable {G K H : Type*} [Group G] [Group K] [Group H]

/-- The canonical diagonal evaluation `G`-homomorphism from `(K, ιK)` into the Cartesian power
`H^{Hom_G(ιK, ιH)}` equipped with the diagonal coefficient map `MonoidHom.pi fun _ ↦ ιH`, sending
`k : K` to `fun φ ↦ φ k`. -/
def evalPiGHom (ιK : G →* K) (ιH : G →* H) :
    GHom ιK (MonoidHom.pi (I := GHom ιK ιH) fun _ ↦ ιH) :=
  GHom.pi id

/-- Definitional formula for `evalPiGHom`. -/
theorem evalPiGHom_def (ιK : G →* K) (ιH : G →* H) :
    evalPiGHom ιK ιH = GHom.pi id :=
  (rfl)

@[simp, grind =]
theorem evalPiGHom_apply (ιK : G →* K) (ιH : G →* H) (k : K) (φ : GHom ιK ιH) :
    evalPiGHom ιK ιH k φ = φ k :=
  (rfl)

@[simp]
theorem proj_comp_evalPiGHom (ιK : G →* K) (ιH : G →* H) (φ : GHom ιK ιH) :
    (GHom.proj (ι := GHom ιK ιH) (fun _ ↦ ιH) φ).comp (evalPiGHom ιK ιH) = φ := by
  ext k
  simp

/-- The kernel of the canonical evaluation `G`-homomorphism `evalPiGHom ιK ιH` is the intersection
of the kernels of all `G`-homomorphisms `(K, ιK) → (H, ιH)`. -/
theorem ker_evalPiGHom (ιK : G →* K) (ιH : G →* H) :
    (evalPiGHom ιK ιH : K →* GHom ιK ιH → H).ker = ⨅ φ : GHom ιK ιH, (φ : K →* H).ker := by
  ext k
  simp [MonoidHom.mem_ker, Subgroup.mem_iInf, funext_iff]

/-- The canonical evaluation `G`-homomorphism `evalPiGHom ιK ιH` is injective if and only if
`(K, ιK)` is separated by `(H, ιH)`. This holds unconditionally, including when `K` is trivial or
`GHom ιK ιH` is empty. -/
theorem injective_evalPiGHom_iff (ιK : G →* K) (ιH : G →* H) :
    Function.Injective (evalPiGHom ιK ιH) ↔ IsSeparatedBy ιK ιH := by
  change Function.Injective ((evalPiGHom ιK ιH : K →* GHom ιK ιH → H) : K → GHom ιK ιH → H) ↔ _
  rw [← MonoidHom.ker_eq_bot_iff, ker_evalPiGHom, isSeparatedBy_iff_iInf_ker]

end EvalPi

section Permanence

variable {G K K₁ K₂ H ι : Type*} [Group G] [Group K] [Group K₁] [Group K₂] [Group H]
variable {Kᵢ : ι → Type*} [∀ i, Group (Kᵢ i)]

/-- Every group with coefficients is separated by itself via the identity `G`-homomorphism. -/
theorem IsSeparatedBy.self (ιK : G →* K) : IsSeparatedBy ιK ιK :=
  (IsDiscriminatedBy.self ιK).isSeparatedBy

/-- Separation is preserved under arbitrary indexed direct products: if each `(Kᵢ i, κ i)` is
separated by `(H, ιH)`, then `(∏ i, Kᵢ i, MonoidHom.pi κ)` is separated by `(H, ιH)`. -/
theorem IsSeparatedBy.pi {κ : ∀ i, G →* Kᵢ i} {ιH : G →* H}
    (h : ∀ i, IsSeparatedBy (κ i) ιH) : IsSeparatedBy (MonoidHom.pi κ) ιH := by
  rw [isSeparatedBy_def]
  intro x hx
  have hne : ∃ i, x i ≠ 1 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hne
  obtain ⟨φ, hφ⟩ := (isSeparatedBy_def _ _).1 (h i) (x i) hi
  exact ⟨φ.comp (GHom.proj κ i), by simpa using hφ⟩

/-- Subdirect-product permanence of separation: if `(K, ιK)` embeds by an injective
`G`-homomorphism into an indexed product of groups `(Kᵢ i, κ i)` each separated by `(H, ιH)`, then
`(K, ιK)` is separated by `(H, ιH)`. -/
theorem IsSeparatedBy.of_injective_pi {ιK : G →* K} {κ : ∀ i, G →* Kᵢ i} {ιH : G →* H}
    (h : ∀ i, IsSeparatedBy (κ i) ιH) (f : GHom ιK (MonoidHom.pi κ))
    (hf : Function.Injective f) : IsSeparatedBy ιK ιH :=
  (IsSeparatedBy.pi h).of_injective f hf

/-- An indexed direct product with two distinct nontrivial factors `Kᵢ i` and `Kᵢ j` (`i ≠ j`) is
never a `G`-domain over any coefficient homomorphism: `Pi.mulSingle i a` commutes with every
coefficient conjugate of `Pi.mulSingle j b`. -/
theorem not_isGDomain_pi (ιPi : G →* ∀ k, Kᵢ k) {i j : ι} (hij : i ≠ j)
    [Nontrivial (Kᵢ i)] [Nontrivial (Kᵢ j)] : ¬IsGDomain ιPi := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (1 : Kᵢ i)
  obtain ⟨b, hb⟩ := exists_ne (1 : Kᵢ j)
  intro hdom
  obtain ⟨g, hg⟩ := (isGDomain_iff ιPi).mp hdom (Pi.mulSingle i a) (Pi.mulSingle j b)
    (fun h ↦ ha (by simpa using congrFun h i))
    (fun h ↦ hb (by simpa using congrFun h j))
  refine hg ?_
  have hconj : ιPi g * Pi.mulSingle j b * (ιPi g)⁻¹ =
      Pi.mulSingle j (ιPi g j * b * (ιPi g j)⁻¹) := by
    ext k
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [Pi.mulSingle_eq_of_ne hkj]
  rw [hconj]
  exact Pi.mulSingle_commute hij a _

/-- **Product Obstruction for Discrimination over a `G`-Domain**: if `(H, ιH)` is a `G`-domain and
`K₁`, `K₂` are nontrivial groups, then for arbitrary coefficient homomorphisms `κ₁ : G →* K₁` and
`κ₂ : G →* K₂`, the direct product `(K₁ × K₂, κ₁.prod κ₂)` is never discriminated by `(H, ιH)`. -/
theorem not_isDiscriminatedBy_prod_of_isGDomain [Nontrivial K₁] [Nontrivial K₂]
    (κ₁ : G →* K₁) (κ₂ : G →* K₂) {ιH : G →* H} (hH : IsGDomain ιH) :
    ¬IsDiscriminatedBy (κ₁.prod κ₂) ιH :=
  fun h ↦ not_isGDomain_prod (κ₁.prod κ₂) (h.isGDomain hH)

/-- **Indexed-Product Obstruction for Discrimination over a `G`-Domain**: if `(H, ιH)` is a
`G`-domain and an indexed family `(Kᵢ k, κ k)` has two distinct indices `i ≠ j` with nontrivial
factors `Kᵢ i` and `Kᵢ j`, then `(∏ k, Kᵢ k, MonoidHom.pi κ)` is never discriminated by
`(H, ιH)`. -/
theorem not_isDiscriminatedBy_pi_of_isGDomain (κ : ∀ k, G →* Kᵢ k) {ιH : G →* H}
    (hH : IsGDomain ιH) {i j : ι} (hij : i ≠ j) [Nontrivial (Kᵢ i)] [Nontrivial (Kᵢ j)] :
    ¬IsDiscriminatedBy (MonoidHom.pi κ) ιH :=
  fun h ↦ not_isGDomain_pi (MonoidHom.pi κ) hij (h.isGDomain hH)

end Permanence

section CartesianPowerCharacterization

/-- **Subdirect / Cartesian-Power Separation Theorem**: for arbitrary groups `G : Type w`,
`K : Type u`, and `H : Type v`, `(K, ιK)` is separated by `(H, ιH)` if and only if there exist an
index type `I : Type (max u v)` and an injective `G`-homomorphism from `(K, ιK)` into the Cartesian
power `(I → H, MonoidHom.pi fun _ ↦ ιH)`. -/
theorem isSeparatedBy_iff_exists_injective_pi {G : Type w} {K : Type u} {H : Type v}
    [Group G] [Group K] [Group H] (ιK : G →* K) (ιH : G →* H) :
    IsSeparatedBy ιK ιH ↔
      ∃ (I : Type (max u v)) (f : GHom ιK (MonoidHom.pi (I := I) fun _ ↦ ιH)),
        Function.Injective f := by
  refine ⟨fun h ↦ ?_, fun ⟨I, f, hf⟩ ↦
    IsSeparatedBy.of_injective_pi (fun _ : I ↦ IsSeparatedBy.self ιH) f hf⟩
  let I : Type (max u v) := ULift.{max u v, max u v} (GHom ιK ιH)
  let f : GHom ιK (MonoidHom.pi (I := I) fun _ ↦ ιH) := GHom.pi fun i ↦ i.down
  refine ⟨I, f, fun x y hxy ↦ (injective_evalPiGHom_iff ιK ιH).2 h ?_⟩
  ext φ
  exact congrFun hxy ⟨φ⟩

/-- Same-universe variant of `isSeparatedBy_iff_exists_injective_pi` for `K, H : Type u`. -/
theorem isSeparatedBy_iff_exists_injective_pi' {G : Type w} {K H : Type u}
    [Group G] [Group K] [Group H] (ιK : G →* K) (ιH : G →* H) :
    IsSeparatedBy ιK ιH ↔
      ∃ (I : Type u) (f : GHom ιK (MonoidHom.pi (I := I) fun _ ↦ ιH)),
        Function.Injective f := by
  simpa using isSeparatedBy_iff_exists_injective_pi ιK ιH

end CartesianPowerCharacterization

/-! ### Quasi-identities, positive diagrams, and the Myasnikov–Remeslennikov `qω`-theorem -/

section Quasivariety

variable {G : Type w} [Group G]

/-- Satisfaction of a universal Horn `G`-quasi-identity `(⋀_{s ∈ S} s = 1) → w = 1` in `(H, ι)`:
every point `v : X → H` annihilating all equations in `S` also annihilates `w`. -/
def HoldsQuasiIdentity {H X : Type*} [Group H] (ι : G →* H) (S : Set (GX G X)) (w : GX G X) :
    Prop :=
  ∀ v : X → H, (∀ s ∈ S, eval ι v s = 1) → eval ι v w = 1

/-- Definitional expansion of `HoldsQuasiIdentity`. -/
theorem holdsQuasiIdentity_def {H X : Type*} [Group H] (ι : G →* H) (S : Set (GX G X))
    (w : GX G X) :
    HoldsQuasiIdentity ι S w ↔ ∀ v : X → H, (∀ s ∈ S, eval ι v s = 1) → eval ι v w = 1 :=
  Iff.rfl

/-- A universal Horn `G`-quasi-identity `(⋀_{s ∈ S} s = 1) → w = 1` holds in `(H, ι)` if and only
if `w` belongs to the `H`-radical `Rad ι S`. -/
@[simp, grind =]
theorem holdsQuasiIdentity_iff_mem_Rad {H X : Type*} [Group H] (ι : G →* H) (S : Set (GX G X))
    (w : GX G X) :
    HoldsQuasiIdentity ι S w ↔ w ∈ Rad ι S := by
  simp [holdsQuasiIdentity_def, mem_Rad, mem_V]

/-- If `(K, ιK)` is separated by `(H, ιH)`, then `Rad ιH S ≤ Rad ιK S` for every system of
equations `S ⊆ G[X]`. -/
theorem IsSeparatedBy.rad_le {K H X : Type*} [Group K] [Group H] {ιK : G →* K} {ιH : G →* H}
    (h : IsSeparatedBy ιK ιH) (S : Set (GX G X)) :
    Rad ιH S ≤ Rad ιK S := by
  intro w hw
  rw [mem_Rad]
  intro u hu
  by_contra hne
  obtain ⟨φ, hφ⟩ := (isSeparatedBy_def _ _).1 h (eval ιK u w) hne
  have hφu : φ ∘ u ∈ V ιH S := by
    rw [mem_V]
    intro s hs
    rw [← map_eval φ, mem_V.1 hu s hs, map_one]
  exact hφ ((map_eval φ w).trans (mem_Rad.1 hw (φ ∘ u) hφu))

/-- Separation transfers every valid `G`-quasi-identity from `(H, ιH)` to `(K, ιK)`. -/
theorem IsSeparatedBy.holdsQuasiIdentity {K H X : Type*} [Group K] [Group H]
    {ιK : G →* K} {ιH : G →* H} (h : IsSeparatedBy ιK ιH) {S : Set (GX G X)} {w : GX G X}
    (hw : HoldsQuasiIdentity ιH S w) :
    HoldsQuasiIdentity ιK S w := by
  rw [holdsQuasiIdentity_iff_mem_Rad] at hw ⊢
  exact IsSeparatedBy.rad_le h S hw

/-- The positive diagram system `D(K, ιK) ⊆ G[K]` of `(K, ιK)` in variable alphabet `K`: the
kernel of the tautological evaluation homomorphism `eval ιK id : G[K] →* K`. -/
def diagramSystem {K : Type*} [Group K] (ιK : G →* K) : Set (GX G K) :=
  ((eval ιK id : GX G K →* K).ker : Set (GX G K))

/-- Definitional formula for `diagramSystem`. -/
theorem diagramSystem_def {K : Type*} [Group K] (ιK : G →* K) :
    diagramSystem ιK = ((eval ιK id : GX G K →* K).ker : Set (GX G K)) :=
  (rfl)

@[simp, grind =]
theorem mem_diagramSystem {K : Type*} [Group K] {ιK : G →* K} {w : GX G K} :
    w ∈ diagramSystem ιK ↔ eval ιK id w = 1 :=
  Iff.rfl

/-- Evaluating a `G`-homomorphism `φ : (K, ιK) → (H, ιH)` as a tuple `K → H` lands in the solution
locus `V ιH (diagramSystem ιK)`. -/
theorem coe_mem_V_diagramSystem {K H : Type*} [Group K] [Group H] {ιK : G →* K} {ιH : G →* H}
    (φ : GHom ιK ιH) :
    (φ : K → H) ∈ V ιH (diagramSystem ιK) := by
  rw [mem_V]
  intro w hw
  have hcomp : (φ : K → H) = φ ∘ id := rfl
  rw [hcomp, ← map_eval φ, mem_diagramSystem.1 hw, map_one]

private theorem diagram_inv_map_mul {K H : Type*} [Group K] [Group H] {ιK : G →* K} {ιH : G →* H}
    {v : K → H} (hv : v ∈ V ιH (diagramSystem ιK)) (x y : K) :
    v (x * y) = v x * v y := by
  let w : GX G K := inr (FreeGroup.of x) * inr (FreeGroup.of y) * (inr (FreeGroup.of (x * y)))⁻¹
  have hw : w ∈ diagramSystem ιK := by
    simp [w, mem_diagramSystem]
  have hev := mem_V.1 hv w hw
  simpa [w, mul_inv_eq_one, eq_comm] using hev

private theorem diagram_inv_map_coeff {K H : Type*} [Group K] [Group H] {ιK : G →* K} {ιH : G →* H}
    {v : K → H} (hv : v ∈ V ιH (diagramSystem ιK)) (g : G) :
    v (ιK g) = ιH g := by
  let w : GX G K := inr (FreeGroup.of (ιK g)) * (inl g)⁻¹
  have hw : w ∈ diagramSystem ιK := by
    simp [w, mem_diagramSystem]
  have hev := mem_V.1 hv w hw
  simpa [w, mul_inv_eq_one] using hev

/-- Canonical bijection between `G`-homomorphisms `(K, ιK) → (H, ιH)` and solutions in `H^K` of
the positive diagram system `diagramSystem ιK`. -/
def diagramHomEquiv {K H : Type*} [Group K] [Group H] (ιK : G →* K) (ιH : G →* H) :
    GHom ιK ιH ≃ V ιH (diagramSystem ιK) where
  toFun φ := ⟨φ, coe_mem_V_diagramSystem φ⟩
  invFun v :=
    { toMonoidHom := MonoidHom.mk' v.1 (diagram_inv_map_mul v.2)
      map_coeff' := diagram_inv_map_coeff v.2 }
  left_inv φ := by
    ext k
    rfl
  right_inv v := by
    ext k
    rfl

@[simp, grind =]
theorem diagramHomEquiv_apply_coe {K H : Type*} [Group K] [Group H]
    (ιK : G →* K) (ιH : G →* H) (φ : GHom ιK ιH) (k : K) :
    (diagramHomEquiv ιK ιH φ : K → H) k = φ k :=
  (rfl)

@[simp, grind =]
theorem diagramHomEquiv_symm_apply {K H : Type*} [Group K] [Group H]
    (ιK : G →* K) (ιH : G →* H) (v : V ιH (diagramSystem ιK)) (k : K) :
    (diagramHomEquiv ιK ιH).symm v k = v.1 k :=
  (rfl)

/-- Evaluating a word `w ∈ G[K]` at the diagram solution `diagramHomEquiv ιK ιH φ` equals applying
`φ` to `eval ιK id w`. -/
@[simp, grind =]
theorem eval_diagramHomEquiv {K H : Type*} [Group K] [Group H]
    (ιK : G →* K) (ιH : G →* H) (φ : GHom ιK ιH) (w : GX G K) :
    eval ιH (diagramHomEquiv ιK ιH φ : K → H) w = φ (eval ιK id w) :=
  (map_eval φ w).symm

/-- `(K, ιK)` is separated by `(H, ιH)` if and only if the radical of its positive diagram system
over `(H, ιH)` is contained in its radical over `(K, ιK)`. -/
theorem isSeparatedBy_iff_Rad_diagramSystem_le {K H : Type*} [Group K] [Group H]
    (ιK : G →* K) (ιH : G →* H) :
    IsSeparatedBy ιK ιH ↔ Rad ιH (diagramSystem ιK) ≤ Rad ιK (diagramSystem ιK) := by
  refine ⟨fun h ↦ IsSeparatedBy.rad_le h (diagramSystem ιK), fun hle ↦ ?_⟩
  rw [isSeparatedBy_def]
  intro k hk
  have hid : (id : K → K) ∈ V ιK (diagramSystem ιK) := by
    rw [mem_V]
    intro w hw
    exact mem_diagramSystem.1 hw
  have hnot : (inr (FreeGroup.of k) : GX G K) ∉ Rad ιK (diagramSystem ιK) := by
    intro hmem
    exact hk (by simpa using mem_Rad.1 hmem id hid)
  have hnotH : (inr (FreeGroup.of k) : GX G K) ∉ Rad ιH (diagramSystem ιK) :=
    fun hmem ↦ hnot (hle hmem)
  rw [mem_Rad] at hnotH
  push Not at hnotH
  obtain ⟨v, hv, hvk⟩ := hnotH
  refine ⟨(diagramHomEquiv ιK ιH).symm ⟨v, hv⟩, ?_⟩
  simpa [eval_inr_of] using hvk

/-- **Myasnikov–Remeslennikov `qω`-Quasivariety Characterization**: `(K, ιK)` is separated by
`(H, ιH)` (with `K : Type u` and `H : Type v`) if and only if `Rad ιH S ≤ Rad ιK S` holds for
every variable type `X : Type u` and every system `S : Set (GX G X)`. -/
theorem isSeparatedBy_iff_forall_Rad_le {K : Type u} {H : Type v} [Group K] [Group H]
    (ιK : G →* K) (ιH : G →* H) :
    IsSeparatedBy ιK ιH ↔ ∀ (X : Type u) (S : Set (GX G X)), Rad ιH S ≤ Rad ιK S :=
  ⟨fun h _ S ↦ IsSeparatedBy.rad_le h S,
    fun h ↦ (isSeparatedBy_iff_Rad_diagramSystem_le ιK ιH).2 (h K (diagramSystem ιK))⟩

/-- Logical Horn formulation of `isSeparatedBy_iff_forall_Rad_le`: `(K, ιK)` is separated by
`(H, ιH)` if and only if every `G`-quasi-identity in variables `X : Type u` valid in `(H, ιH)`
also holds in `(K, ιK)`. -/
theorem isSeparatedBy_iff_forall_holdsQuasiIdentity {K : Type u} {H : Type v} [Group K] [Group H]
    (ιK : G →* K) (ιH : G →* H) :
    IsSeparatedBy ιK ιH ↔
      ∀ (X : Type u) (S : Set (GX G X)) (w : GX G X),
        HoldsQuasiIdentity ιH S w → HoldsQuasiIdentity ιK S w := by
  rw [isSeparatedBy_iff_forall_Rad_le]
  refine forall₂_congr fun X S ↦ ?_
  exact ⟨fun h w hw ↦ (holdsQuasiIdentity_iff_mem_Rad _ _ _).2
    (h ((holdsQuasiIdentity_iff_mem_Rad _ _ _).1 hw)),
    fun h w hw ↦ (holdsQuasiIdentity_iff_mem_Rad _ _ _).1
      (h w ((holdsQuasiIdentity_iff_mem_Rad _ _ _).2 hw))⟩

/-- **Myasnikov–Remeslennikov `qω`-Quasivariety Theorem (`List.TFAE`)**: for `G : Type w`,
`K : Type u`, and `H : Type v`, the following four conditions are equivalent:
1. `(K, ιK)` is separated by `(H, ιH)`;
2. `(K, ιK)` embeds via an injective `G`-homomorphism into a Cartesian power of `(H, ιH)`;
3. `Rad ιH S ≤ Rad ιK S` for every variable type `X : Type u` and system `S : Set (GX G X)`;
4. `Rad ιH (diagramSystem ιK) ≤ Rad ιK (diagramSystem ιK)`. -/
theorem isSeparatedBy_tfae {K : Type u} {H : Type v}
    [Group K] [Group H] (ιK : G →* K) (ιH : G →* H) :
    List.TFAE
      [IsSeparatedBy ιK ιH,
       ∃ (I : Type (max u v)) (f : GHom ιK (MonoidHom.pi (I := I) fun _ ↦ ιH)),
         Function.Injective f,
       ∀ (X : Type u) (S : Set (GX G X)), Rad ιH S ≤ Rad ιK S,
       Rad ιH (diagramSystem ιK) ≤ Rad ιK (diagramSystem ιK)] := by
  tfae_have 1 ↔ 2 := isSeparatedBy_iff_exists_injective_pi ιK ιH
  tfae_have 1 → 3 := fun h _ S ↦ IsSeparatedBy.rad_le h S
  tfae_have 3 → 4 := fun h ↦ h K (diagramSystem ιK)
  tfae_have 4 → 1 := (isSeparatedBy_iff_Rad_diagramSystem_le ιK ιH).2
  tfae_finish

end Quasivariety

/-! ### Finitary `G`-quasivarieties over equationally Noetherian groups -/

section FinitaryQuasivariety

variable {G H K X : Type*} [Group G] [Group H] [Group K]

/-- **Finitary `G`-Quasivariety Theorem over Equationally Noetherian Groups**: suppose `(H, ιH)`
is equationally Noetherian, `X` is finite, and `(K, ιK)` is generated over `G` by `X` via a
surjective `G`-homomorphism `π : GHom inl ιK`. Then `(K, ιK)` is separated by `(H, ιH)` if and
only if `Rad ιH (S : Set (GX G X)) ≤ Rad ιK (S : Set (GX G X))` holds for every finite subset
`S : Finset (GX G X)`. -/
theorem isSeparatedBy_iff_forall_finset_Rad_le [Finite X] {ιH : G →* H} {ιK : G →* K}
    (hH : IsEquationallyNoetherian ιH) (π : GHom (inl : G →* GX G X) ιK)
    (hπ : Function.Surjective π) :
    IsSeparatedBy ιK ιH ↔
      ∀ S : Finset (GX G X), Rad ιH (S : Set (GX G X)) ≤ Rad ιK (S : Set (GX G X)) := by
  refine ⟨fun h S ↦ IsSeparatedBy.rad_le h (S : Set (GX G X)), fun hfin ↦ ?_⟩
  rw [isSeparatedBy_iff_Rad_ker_eq π hπ]
  refine le_antisymm ?_ (subset_Rad _)
  obtain ⟨S₀, hS₀, hS₀fin, hRad⟩ :=
    hH.exists_finite_Rad_eq ((π : GX G X →* K).ker : Set (GX G X))
  let F : Finset (GX G X) := hS₀fin.toFinset
  have hFcoe : (F : Set (GX G X)) = S₀ := hS₀fin.coe_toFinset
  let v₀ : X → K := fun x ↦ π (inr (FreeGroup.of x))
  have heval_v₀ : eval ιK v₀ = (π : GX G X →* K) :=
    eval_eq_of_comp_inl π.comp_coeff
  have hv₀ : v₀ ∈ V ιK (F : Set (GX G X)) := by
    rw [mem_V]
    intro s hs
    rw [heval_v₀]
    exact hS₀ (hFcoe ▸ hs)
  intro w hw
  have hwF : w ∈ Rad ιH (F : Set (GX G X)) := by
    rwa [hFcoe, hRad]
  have hwK : w ∈ Rad ιK (F : Set (GX G X)) := hfin F hwF
  rw [MonoidHom.mem_ker, ← heval_v₀]
  exact mem_Rad.1 hwK v₀ hv₀

/-- Logical Horn formulation of `isSeparatedBy_iff_forall_finset_Rad_le`: over an equationally
Noetherian target `(H, ιH)`, a group `(K, ιK)` generated over `G` by a finite type `X` via a
surjective `G`-homomorphism `π : GHom inl ιK` is separated by `(H, ιH)` if and only if every
finitary `G`-quasi-identity in variables `X` valid in `(H, ιH)` holds in `(K, ιK)`. -/
theorem isSeparatedBy_iff_forall_finset_holdsQuasiIdentity [Finite X] {ιH : G →* H} {ιK : G →* K}
    (hH : IsEquationallyNoetherian ιH) (π : GHom (inl : G →* GX G X) ιK)
    (hπ : Function.Surjective π) :
    IsSeparatedBy ιK ιH ↔
      ∀ (S : Finset (GX G X)) (w : GX G X),
        HoldsQuasiIdentity ιH (S : Set (GX G X)) w →
          HoldsQuasiIdentity ιK (S : Set (GX G X)) w := by
  rw [isSeparatedBy_iff_forall_finset_Rad_le hH π hπ]
  refine forall_congr' fun S ↦ ?_
  exact ⟨fun h w hw ↦ (holdsQuasiIdentity_iff_mem_Rad _ _ _).2
    (h ((holdsQuasiIdentity_iff_mem_Rad _ _ _).1 hw)),
    fun h w hw ↦ (holdsQuasiIdentity_iff_mem_Rad _ _ _).1
      (h w ((holdsQuasiIdentity_iff_mem_Rad _ _ _).2 hw))⟩

/-- `Fin m`-indexed finitary `G`-quasivariety characterization of separation over an equationally
Noetherian target `(H, ιH)` for a group `(K, ιK)` finitely generated over `G` by `X`. -/
theorem isSeparatedBy_iff_forall_nat_finset_Rad_le [Finite X] {ιH : G →* H} {ιK : G →* K}
    (hH : IsEquationallyNoetherian ιH) (π : GHom (inl : G →* GX G X) ιK)
    (hπ : Function.Surjective π) :
    IsSeparatedBy ιK ιH ↔
      ∀ (m : ℕ) (S : Finset (GX G (Fin m))),
        Rad ιH (S : Set (GX G (Fin m))) ≤ Rad ιK (S : Set (GX G (Fin m))) := by
  refine ⟨fun h m S ↦ IsSeparatedBy.rad_le h (S : Set (GX G (Fin m))), fun hnat ↦ ?_⟩
  rw [isSeparatedBy_iff_forall_finset_Rad_le hH π hπ]
  intro S
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let f : GX G X →* GX G (Fin m) := Monoid.Coprod.map (.id G) (FreeGroup.map e)
  let T : Finset (GX G (Fin m)) := S.image f
  have hTcoe : (T : Set (GX G (Fin m))) = f '' (S : Set (GX G X)) := Finset.coe_image
  intro w hw
  rw [mem_Rad]
  intro u hu
  have hu' : u ∘ e.symm ∈ V ιK (T : Set (GX G (Fin m))) := by
    rw [mem_V]
    intro t ht
    obtain ⟨s, hs, rfl⟩ := hTcoe ▸ ht
    simpa [f, Function.comp_assoc] using mem_V.1 hu s hs
  have hwT : f w ∈ Rad ιH (T : Set (GX G (Fin m))) := by
    rw [mem_Rad]
    intro v hv
    have hvS : v ∘ e ∈ V ιH (S : Set (GX G X)) := by
      rw [mem_V]
      intro s hs
      have hfs : f s ∈ (T : Set (GX G (Fin m))) := hTcoe ▸ ⟨s, hs, rfl⟩
      simpa [f] using mem_V.1 hv (f s) hfs
    simpa [f] using mem_Rad.1 hw (v ∘ e) hvS
  have hwTK : f w ∈ Rad ιK (T : Set (GX G (Fin m))) := hnat m T hwT
  simpa [f, Function.comp_assoc] using mem_Rad.1 hwTK (u ∘ e.symm) hu'

end FinitaryQuasivariety

/-! ### Non-vacuity witnesses on `FreeGroup (Fin 2)` and `Multiplicative (ZMod 2)` -/

section Witnesses

open FreeGroup

/-- Over trivial coefficients `1 : Unit →* FreeGroup (Fin 2)`, the direct square
`FreeGroup (Fin 2) × FreeGroup (Fin 2)` is separated by `FreeGroup (Fin 2)` yet is not
discriminated by `FreeGroup (Fin 2)`. -/
theorem freeGroup_fin_two_prod_separated_not_discriminated_one :
    IsSeparatedBy
        (1 : Unit →* FreeGroup (Fin 2) × FreeGroup (Fin 2))
        (1 : Unit →* FreeGroup (Fin 2)) ∧
      ¬IsDiscriminatedBy
        (1 : Unit →* FreeGroup (Fin 2) × FreeGroup (Fin 2))
        (1 : Unit →* FreeGroup (Fin 2)) := by
  have hprod :
      ((1 : Unit →* FreeGroup (Fin 2)).prod (1 : Unit →* FreeGroup (Fin 2))) =
        (1 : Unit →* FreeGroup (Fin 2) × FreeGroup (Fin 2)) := by
    ext <;> simp
  refine ⟨hprod ▸ (IsSeparatedBy.self _).prod (IsSeparatedBy.self _), fun hdisc ↦ ?_⟩
  have hct : Group.IsCommTransitive (FreeGroup (Fin 2) × FreeGroup (Fin 2)) := by
    classical
    refine IsFreeGroup.isCommTransitive.of_forall_exists_monoidHom
      (H := FreeGroup (Fin 2)) fun x y hx hy ↦ ?_
    obtain ⟨φ, hφ⟩ := (isDiscriminatedBy_def _ _).1 hdisc {x, y} (by simp [hx, hy])
    exact ⟨φ, hφ x (by simp), hφ y (by simp)⟩
  exact Group.not_isCommTransitive_prod_of_nontrivial
    (fun hc ↦ not_subsingleton (Fin 2) (FreeGroup.isMulCommutative_iff_subsingleton.mp hc))
    hct

/-- Over `FreeGroup (Fin 2)` as its own coefficient group via `.id (FreeGroup (Fin 2))` and the
diagonal coefficient embedding `(.id _).prod (.id _)`, the direct square
`FreeGroup (Fin 2) × FreeGroup (Fin 2)` is separated by `FreeGroup (Fin 2)` yet is not
discriminated by `FreeGroup (Fin 2)`. -/
theorem freeGroup_fin_two_prod_separated_not_discriminated_id :
    IsSeparatedBy
        ((MonoidHom.id (FreeGroup (Fin 2))).prod (MonoidHom.id (FreeGroup (Fin 2))))
        (MonoidHom.id (FreeGroup (Fin 2))) ∧
      ¬IsDiscriminatedBy
        ((MonoidHom.id (FreeGroup (Fin 2))).prod (MonoidHom.id (FreeGroup (Fin 2))))
        (MonoidHom.id (FreeGroup (Fin 2))) :=
  ⟨(IsSeparatedBy.self _).prod (IsSeparatedBy.self _),
    not_isDiscriminatedBy_prod_of_isGDomain _ _ FreeGroup.isGDomain_id⟩

/-- Over trivial coefficients, `(Multiplicative (ZMod 2), 1)` is not separated by
`(FreeGroup (Fin 2), 1)`, witnessed by the single-variable finitary quasi-identity
`x ^ 2 = 1 → x = 1` holding in `FreeGroup (Fin 2)` and failing in `Multiplicative (ZMod 2)`. -/
theorem zmod_two_not_isSeparatedBy_freeGroup_fin_two :
    HoldsQuasiIdentity (1 : Unit →* FreeGroup (Fin 2))
        {(inr (of ()) : GX Unit Unit) ^ 2} (inr (of ())) ∧
      ¬HoldsQuasiIdentity (1 : Unit →* Multiplicative (ZMod 2))
        {(inr (of ()) : GX Unit Unit) ^ 2} (inr (of ())) ∧
      ¬IsSeparatedBy (1 : Unit →* Multiplicative (ZMod 2)) (1 : Unit →* FreeGroup (Fin 2)) := by
  have hholds :
      HoldsQuasiIdentity (1 : Unit →* FreeGroup (Fin 2))
        {(inr (of ()) : GX Unit Unit) ^ 2} (inr (of ())) := by
    rw [holdsQuasiIdentity_def]
    intro v hv
    have hv2 : v () ^ 2 = 1 := by
      simpa using hv _ (Set.mem_singleton _)
    simpa using (pow_eq_one_iff_left (a := v ()) two_ne_zero).1 hv2
  have hfails :
      ¬HoldsQuasiIdentity (1 : Unit →* Multiplicative (ZMod 2))
        {(inr (of ()) : GX Unit Unit) ^ 2} (inr (of ())) := by
    rw [holdsQuasiIdentity_def]
    intro h
    have hv : ∀ s ∈ ({(inr (of ()) : GX Unit Unit) ^ 2} : Set (GX Unit Unit)),
        eval (1 : Unit →* Multiplicative (ZMod 2)) (fun _ ↦ Multiplicative.ofAdd 1) s = 1 := by
      rintro _ rfl
      simp only [map_pow, eval_inr, lift_apply_of]
      decide
    have h1 := h (fun _ ↦ Multiplicative.ofAdd 1) hv
    simp only [eval_inr, lift_apply_of] at h1
    exact absurd h1 (by decide)
  exact ⟨hholds, hfails, fun hsep ↦ hfails (IsSeparatedBy.holdsQuasiIdentity hsep hholds)⟩

end Witnesses

end PaperLib.GroupAlgGeom
