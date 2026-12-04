module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Defs.Basic
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

/-!
# Central Group Extensions, the Short Five Lemma, and Inhomogeneous Two-Cocycles

This module develops central group extensions on top of `Mathlib` and `TauCeti`, together with
curried inhomogeneous $2$-cocycles, $1$-cochain coboundaries, antisymmetrized pairings, and
bilinear character cup products bridged to low-degree group cohomology:

1. **Central Group Extensions, `TauCeti` Bridges, and the Short Five Lemma**:
   We introduce `GroupExtension.IsCentral` on a short exact sequence
   $1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$, prove its equivalence with
   `MonoidHom.IsCentralExtension` on $p$ and on `GroupExtension.ofSurjective` as well as with
   triviality of `GroupExtension.conjAct`, establish fiber uniqueness, subgroup preimage
   containment and topological openness, construct the direct product extension
   `GroupExtension.prod` and its canonical equivalence `GroupExtension.semidirectOneEquivProd`
   with `SemidirectProduct.toGroupExtension` for the trivial action, and record Short Five Lemma
   evaluation/inverse lemmas and centrality invariance across `GroupExtension.Equiv` (via
   `GroupExtension.Equiv.inl_range_le_center`), together with nontrivial positive and negative
   witnesses on $\mathbb{Z}/2\mathbb{Z}$ and $\mathfrak{S}_3$.
2. **Inhomogeneous $2$-Cocycles, Cohomology Bridges, and Character Cup Products**:
   We define curried inhomogeneous $2$-cocycles (`groupCohomology.IsTwoCocycle`), $1$-cochain
   coboundaries (`groupCohomology.coboundary`, `groupCohomology.IsCoboundary`), antisymmetrized
   $2$-cochains (`groupCohomology.antisymCup`), and bilinear character cup-product $2$-cocycles
   (`groupCohomology.cupCocycle`), prove additive closure and alternating coboundary obstructions on
   commuting pairs, bridge uncurried cochains to `groupCohomology.IsCocycle₂`,
   `groupCohomology.IsCoboundary₂`, `groupCohomology.d₁₂`, `groupCohomology.cocycles₂`, and
   `groupCohomology.coboundaries₂` for trivial actions, and exhibit nontrivial witnesses on
   $\mathbb{Z}/3\mathbb{Z}$.

## Main declarations

* `GroupExtension.IsCentral`, `GroupExtension.isCentral_iff_isCentralExtension_rightHom`,
  `GroupExtension.isCentral_ofSurjective_iff`, `GroupExtension.isCentral_iff_conjAct_eq_one`,
  `GroupExtension.Equiv.isCentral_iff`: central group extensions, bridges to
  `MonoidHom.IsCentralExtension` and `GroupExtension.ofSurjective`, conjugation criterion, and
  invariance under equivalences of extensions.
* `GroupExtension.prod`, `GroupExtension.semidirectOneEquivProd`,
  `GroupExtension.prod_isCentral_iff`, `GroupExtension.isCentral_prod`: direct product group
  extensions, equivalence with trivial-action semidirect product extensions, and centrality
  characterization.
* `groupCohomology.IsTwoCocycle`, `groupCohomology.coboundary`, `groupCohomology.IsCoboundary`,
  `groupCohomology.isCocycle₂_uncurry_iff_isTwoCocycle`,
  `groupCohomology.isCoboundary₂_uncurry_iff_isCoboundary`, `groupCohomology.d₁₂_trivial_apply`,
  `groupCohomology.mem_cocycles₂_trivial_iff_isTwoCocycle`,
  `groupCohomology.mem_coboundaries₂_trivial_iff_isCoboundary`: curried inhomogeneous $2$-cocycles
  and $2$-coboundaries and their comparison with low-degree group cohomology for trivial actions.
* `groupCohomology.antisymCup`, `groupCohomology.cupCocycle`: antisymmetrized $2$-cochains and
  bilinear character cup-product $2$-cocycles.

## Source correspondence

* `sec:central-extension` — Central group extensions, the Short Five Lemma, and inhomogeneous
  two-cocycles and character cup products.
* `def:central-group-extension` — `GroupExtension.IsCentral`, `GroupExtension.isCentral_iff`,
  `GroupExtension.isCentral_iff_isCentralExtension_rightHom`,
  `GroupExtension.IsCentral.isCentralExtension_rightHom`,
  `GroupExtension.isCentral_ofSurjective_iff`,
  `MonoidHom.IsCentralExtension.isCentral_ofSurjective`, `GroupExtension.prod`,
  `GroupExtension.prod_def`, `GroupExtension.prod_inl_apply`, `GroupExtension.prod_rightHom_apply`.
* `lem:central-extension-basic` — `GroupExtension.rightHom_eq_one_iff`,
  `GroupExtension.rightHom_eq_iff`, `GroupExtension.existsUnique_of_rightHom_eq`,
  `GroupExtension.IsCentral.inl_mem_center`, `GroupExtension.IsCentral.inl_mul_comm`,
  `GroupExtension.isCentral_iff_conjAct_eq_one`, `GroupExtension.range_inl_le_comap`,
  `GroupExtension.isOpen_comap_rightHom`, `GroupExtension.semidirectOneEquivProd`,
  `GroupExtension.semidirectOneEquivProd_def`, `GroupExtension.semidirectOneEquivProd_apply`,
  `GroupExtension.semidirectOneEquivProd_symm_apply`, `GroupExtension.prod_isCentral_iff`,
  `GroupExtension.isCentral_prod`, `GroupExtension.exists_isCentral`,
  `GroupExtension.not_isCentral_prod_perm_fin_three`, `GroupExtension.exists_not_isCentral`.
* `thm:group-extension-short-five` — `GroupExtension.Equiv.ofMonoidHom_apply`,
  `GroupExtension.Equiv.map_ofMonoidHom_symm`, `GroupExtension.Equiv.ofMonoidHom_symm_map`,
  `GroupExtension.Equiv.ofMonoidHom_symm_inl`,
  `GroupExtension.bijective_of_comp_inl_of_rightHom_comp`, `GroupExtension.IsCentral.of_equiv`,
  `GroupExtension.Equiv.isCentral_iff`.
* `def:inhomogeneous-two-cocycles` — `groupCohomology.antisymCup`,
  `groupCohomology.antisymCup_def`, `groupCohomology.antisymCup_apply`,
  `groupCohomology.IsTwoCocycle`, `groupCohomology.isTwoCocycle_iff`,
  `groupCohomology.coboundary`, `groupCohomology.coboundary_def`,
  `groupCohomology.coboundary_apply`, `groupCohomology.IsCoboundary`,
  `groupCohomology.isCoboundary_iff`, `groupCohomology.cupCocycle`,
  `groupCohomology.cupCocycle_def`, `groupCohomology.cupCocycle_apply`.
* `prop:cocycle-cohomology-and-cup` — `groupCohomology.isTwoCocycle_zero`,
  `groupCohomology.IsTwoCocycle.add`, `groupCohomology.IsTwoCocycle.neg`,
  `groupCohomology.IsTwoCocycle.sub`, `groupCohomology.IsTwoCocycle.comp_hom`,
  `groupCohomology.coboundary_zero`, `groupCohomology.coboundary_add`,
  `groupCohomology.coboundary_neg`, `groupCohomology.coboundary_sub`,
  `groupCohomology.coboundary_eq_iff`, `groupCohomology.coboundary_eq_zero_of_map_mul`,
  `groupCohomology.coboundary_add_of_map_mul`, `groupCohomology.coboundary_add_toAdd_hom`,
  `groupCohomology.isTwoCocycle_coboundary`, `groupCohomology.isCoboundary_coboundary`,
  `groupCohomology.IsCoboundary.isTwoCocycle`, `groupCohomology.isCoboundary_zero`,
  `groupCohomology.IsCoboundary.neg`, `groupCohomology.isCoboundary_neg_iff`,
  `groupCohomology.IsCoboundary.add`, `groupCohomology.IsCoboundary.sub`,
  `groupCohomology.IsCoboundary.comp_hom`,
  `groupCohomology.isCocycle₂_uncurry_iff_isTwoCocycle`,
  `groupCohomology.isCoboundary₂_uncurry_iff_isCoboundary`,
  `groupCohomology.d₁₂_trivial_apply`, `groupCohomology.d₁₂_trivial_neg`,
  `groupCohomology.mem_cocycles₂_trivial_iff_isTwoCocycle`,
  `groupCohomology.mem_coboundaries₂_trivial_iff_isCoboundary`,
  `groupCohomology.antisymCup_self`, `groupCohomology.antisymCup_swap`,
  `groupCohomology.antisymCup_coboundary_of_comm`,
  `groupCohomology.antisymCup_eq_zero_of_isCoboundary`,
  `groupCohomology.not_isCoboundary_of_antisymCup_ne_zero`,
  `groupCohomology.cupCocycle_one_left`, `groupCohomology.cupCocycle_one_right`,
  `groupCohomology.cupCocycle_mul_left`, `groupCohomology.cupCocycle_mul_right`,
  `groupCohomology.cupCocycle_comp_hom`, `groupCohomology.isTwoCocycle_cupCocycle`,
  `groupCohomology.antisymCup_cupCocycle_apply`, `groupCohomology.antisymCup_cupCocycle_self`,
  `groupCohomology.coboundary_ite_one_ne_zero`, `groupCohomology.exists_isCoboundary`,
  `groupCohomology.not_isTwoCocycle_indicator`, `groupCohomology.exists_not_isTwoCocycle`,
  `groupCohomology.not_isCoboundary_indicator`, `groupCohomology.exists_not_isCoboundary`,
  `groupCohomology.cupCocycle_id_ne_zero`, `groupCohomology.exists_isTwoCocycle`.
-/

public section

namespace GroupExtension

section FibersAndCentrality

variable {Z E G : Type*} [Group Z] [Group E] [Group G]

/-- In any group extension $1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$, an element $e \in E$
satisfies $p(e) = 1$ if and only if $e = i(z)$ for some $z \in Z$. -/
theorem rightHom_eq_one_iff (S : GroupExtension Z E G) (e : E) :
    S.rightHom e = 1 ↔ ∃ z : Z, S.inl z = e := by
  rw [← MonoidHom.mem_ker, ← S.range_inl_eq_ker_rightHom, MonoidHom.mem_range]

/-- In any group extension $1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$, two elements
$e_1, e_2 \in E$ have the same image in $G$ if and only if $e_1 = i(z) e_2$ for some $z \in Z$. -/
theorem rightHom_eq_iff (S : GroupExtension Z E G) (e₁ e₂ : E) :
    S.rightHom e₁ = S.rightHom e₂ ↔ ∃ z : Z, e₁ = S.inl z * e₂ := by
  constructor
  · intro hp
    have h1 : S.rightHom (e₁ * e₂⁻¹) = 1 := by
      rw [map_mul, map_inv, hp, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (S.rightHom_eq_one_iff (e₁ * e₂⁻¹)).mp h1
    exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩
  · rintro ⟨z, rfl⟩
    rw [map_mul, S.rightHom_inl, one_mul]

/-- In any group extension $1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$, if
$p(e_1) = p(e_2)$, then there exists a unique $z \in Z$ such that $e_1 = i(z) e_2$. -/
theorem existsUnique_of_rightHom_eq (S : GroupExtension Z E G) {e₁ e₂ : E}
    (hp : S.rightHom e₁ = S.rightHom e₂) :
    ∃! z : Z, e₁ = S.inl z * e₂ := by
  obtain ⟨z, hz⟩ := (S.rightHom_eq_iff e₁ e₂).mp hp
  exact ⟨z, hz, fun z' hz' ↦ S.inl_injective (mul_right_cancel (hz'.symm.trans hz))⟩

/-- A group extension $1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$ is *central* if the image
of $i : Z \to* E$ is contained in the center of $E$. -/
def IsCentral (S : GroupExtension Z E G) : Prop :=
  S.inl.range ≤ Subgroup.center E

/-- Unfolding characterization of `GroupExtension.IsCentral`. -/
@[simp, grind =]
theorem isCentral_iff (S : GroupExtension Z E G) :
    S.IsCentral ↔ S.inl.range ≤ Subgroup.center E := by
  rfl

/-- Every element $i(z)$ of a central group extension lies in the center of $E$. -/
theorem IsCentral.inl_mem_center {S : GroupExtension Z E G} (h : S.IsCentral) (z : Z) :
    S.inl z ∈ Subgroup.center E :=
  h ⟨z, rfl⟩

/-- In a central group extension, $i(z)$ commutes with every element $e \in E$. -/
theorem IsCentral.inl_mul_comm {S : GroupExtension Z E G} (h : S.IsCentral) (z : Z) (e : E) :
    S.inl z * e = e * S.inl z :=
  (Subgroup.mem_center_iff.mp (h.inl_mem_center z) e).symm

/-- A group extension $S$ is central if and only if its right projection `S.rightHom` satisfies
`MonoidHom.IsCentralExtension`. -/
theorem isCentral_iff_isCentralExtension_rightHom (S : GroupExtension Z E G) :
    S.IsCentral ↔ S.rightHom.IsCentralExtension := by
  rw [isCentral_iff, S.range_inl_eq_ker_rightHom]
  exact ⟨fun h ↦ ⟨S.rightHom_surjective, h⟩, fun h ↦ h.ker_le_center⟩

/-- The projection `S.rightHom` of a central group extension $S$ is a central extension
homomorphism. -/
theorem IsCentral.isCentralExtension_rightHom {S : GroupExtension Z E G} (h : S.IsCentral) :
    S.rightHom.IsCentralExtension :=
  (S.isCentral_iff_isCentralExtension_rightHom).mp h

/-- For a surjective homomorphism $f : E \to* G$, the canonical extension
`GroupExtension.ofSurjective` of $G$ by $\ker(f)$ is central if and only if $f$ satisfies
`MonoidHom.IsCentralExtension`. -/
theorem isCentral_ofSurjective_iff {f : E →* G} (hf : Function.Surjective f) :
    (GroupExtension.ofSurjective hf).IsCentral ↔ f.IsCentralExtension := by
  rw [isCentral_iff_isCentralExtension_rightHom, ofSurjective_rightHom]

/-- Any central extension homomorphism $f : E \to* G$ induces a central `GroupExtension` via
`GroupExtension.ofSurjective`. -/
theorem _root_.MonoidHom.IsCentralExtension.isCentral_ofSurjective {f : E →* G}
    (hf : f.IsCentralExtension) :
    (GroupExtension.ofSurjective hf.surjective).IsCentral :=
  (isCentral_ofSurjective_iff hf.surjective).mpr hf

/-- A group extension $S$ is central if and only if its canonical conjugation action
`GroupExtension.conjAct` ($E \to* \mathrm{MulAut}(Z)$) is the trivial homomorphism. -/
theorem isCentral_iff_conjAct_eq_one (S : GroupExtension Z E G) :
    S.IsCentral ↔ S.conjAct = 1 := by
  constructor
  · intro h
    ext e z
    apply S.inl_injective
    rw [S.inl_conjAct_comm, ← h.inl_mul_comm z e, mul_inv_cancel_right, MonoidHom.one_apply,
      MulAut.one_apply]
  · intro h x hx
    rcases hx with ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro e
    have hez : S.conjAct e z = z := by rw [h, MonoidHom.one_apply, MulAut.one_apply]
    have hconj := inl_conjAct_comm S (e := e) (n := z)
    rw [hez] at hconj
    exact eq_mul_of_mul_inv_eq hconj.symm

/-- For every subgroup $N \le G$ in a group extension
$1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$, the preimage subgroup $p^{-1}(N) \le E$
contains $\mathrm{im}(i)$. -/
theorem range_inl_le_comap (S : GroupExtension Z E G) (N : Subgroup G) :
    S.inl.range ≤ N.comap S.rightHom := by
  rw [S.range_inl_eq_ker_rightHom]
  intro e he
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp he]
  exact N.one_mem

/-- In a group extension $1 \to Z \xrightarrow{i} E \xrightarrow{p} G \to 1$ between topological
spaces with continuous projection $p : E \to* G$, the preimage $p^{-1}(N)$ of any open subgroup
$N \le G$ is open in $E$. -/
theorem isOpen_comap_rightHom [TopologicalSpace E] [TopologicalSpace G]
    (S : GroupExtension Z E G) (hp : Continuous S.rightHom) {N : Subgroup G}
    (hN : IsOpen (N : Set G)) :
    IsOpen (N.comap S.rightHom : Set E) :=
  hp.isOpen_preimage (N : Set G) hN

end FibersAndCentrality

section ShortFiveAndEquiv

variable {Z E₁ E₂ G : Type*} [Group Z] [Group E₁] [Group E₂] [Group G]

/-- Evaluating the Short Five Lemma equivalence `GroupExtension.Equiv.ofMonoidHom` at $e \in E_1$
agrees with $f(e)$. -/
@[simp]
theorem Equiv.ofMonoidHom_apply {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (f : E₁ →* E₂) (comp_inl : f.comp S₁.inl = S₂.inl)
    (rightHom_comp : S₂.rightHom.comp f = S₁.rightHom) (e : E₁) :
    Equiv.ofMonoidHom f comp_inl rightHom_comp e = f e := by
  rfl

/-- Applying $f$ to the inverse of `GroupExtension.Equiv.ofMonoidHom` recovers $e' \in E_2$. -/
@[simp]
theorem Equiv.map_ofMonoidHom_symm {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (f : E₁ →* E₂) (comp_inl : f.comp S₁.inl = S₂.inl)
    (rightHom_comp : S₂.rightHom.comp f = S₁.rightHom) (e' : E₂) :
    f ((Equiv.ofMonoidHom f comp_inl rightHom_comp).symm e') = e' :=
  (Equiv.ofMonoidHom f comp_inl rightHom_comp).apply_symm_apply e'

/-- Applying the inverse of `GroupExtension.Equiv.ofMonoidHom` to $f(e)$ recovers $e \in E_1$. -/
@[simp]
theorem Equiv.ofMonoidHom_symm_map {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (f : E₁ →* E₂) (comp_inl : f.comp S₁.inl = S₂.inl)
    (rightHom_comp : S₂.rightHom.comp f = S₁.rightHom) (e : E₁) :
    (Equiv.ofMonoidHom f comp_inl rightHom_comp).symm (f e) = e :=
  (Equiv.ofMonoidHom f comp_inl rightHom_comp).symm_apply_apply e

/-- The inverse of `GroupExtension.Equiv.ofMonoidHom` sends $i_2(z)$ to $i_1(z)$. -/
theorem Equiv.ofMonoidHom_symm_inl {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (f : E₁ →* E₂) (comp_inl : f.comp S₁.inl = S₂.inl)
    (rightHom_comp : S₂.rightHom.comp f = S₁.rightHom) (z : Z) :
    (Equiv.ofMonoidHom f comp_inl rightHom_comp).symm (S₂.inl z) = S₁.inl z :=
  (Equiv.ofMonoidHom f comp_inl rightHom_comp).symm.map_inl z

/-- **Short Five Lemma**: any group homomorphism $f : E_1 \to* E_2$ intertwining the inclusions of
$Z$ and projections to $G$ in two group extensions is bijective. -/
theorem bijective_of_comp_inl_of_rightHom_comp
    {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (f : E₁ →* E₂) (comp_inl : f.comp S₁.inl = S₂.inl)
    (rightHom_comp : S₂.rightHom.comp f = S₁.rightHom) :
    Function.Bijective f :=
  (Equiv.ofMonoidHom f comp_inl rightHom_comp).bijective

/-- Forward transfer of `GroupExtension.IsCentral` across an equivalence of group extensions. -/
theorem IsCentral.of_equiv {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (h₁ : S₁.IsCentral) (e : S₁.Equiv S₂) : S₂.IsCentral :=
  e.inl_range_le_center h₁

/-- Invariance of `GroupExtension.IsCentral` across an equivalence of group extensions. -/
theorem Equiv.isCentral_iff {S₁ : GroupExtension Z E₁ G} {S₂ : GroupExtension Z E₂ G}
    (e : S₁.Equiv S₂) : S₁.IsCentral ↔ S₂.IsCentral :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end ShortFiveAndEquiv

section DirectProductExtensions

variable (Z G : Type*) [Group Z] [Group G]

/-- The direct product group extension
$1 \to Z \xrightarrow{z \mapsto (1, z)} G \times Z \xrightarrow{(g, z) \mapsto g} G \to 1$. -/
def prod : GroupExtension Z (G × Z) G where
  inl := MonoidHom.inr G Z
  rightHom := MonoidHom.fst G Z
  inl_injective _ _ h := (Prod.ext_iff.mp h).2
  range_inl_eq_ker_rightHom := by
    ext ⟨g, z⟩
    simp [MonoidHom.mem_range, Subgroup.mem_prod, Prod.ext_iff, eq_comm]
  rightHom_surjective g := ⟨(g, 1), rfl⟩

/-- Structural characterization of the inclusion and projection homomorphisms of
`GroupExtension.prod`. -/
theorem prod_def :
    (prod Z G).inl = MonoidHom.inr G Z ∧ (prod Z G).rightHom = MonoidHom.fst G Z := by
  exact ⟨rfl, rfl⟩

/-- Pointwise evaluation of `GroupExtension.inl` on `GroupExtension.prod`. -/
@[simp, grind =]
theorem prod_inl_apply (z : Z) : (prod Z G).inl z = (1, z) := by
  rfl

/-- Pointwise evaluation of `GroupExtension.rightHom` on `GroupExtension.prod`. -/
@[simp, grind =]
theorem prod_rightHom_apply (x : G × Z) : (prod Z G).rightHom x = x.1 := by
  rfl

/-- The canonical equivalence between `SemidirectProduct.toGroupExtension` for the trivial action
$1 : G \to* \mathrm{MulAut}(Z)$ and the direct product extension `GroupExtension.prod` of $Z$ and
$G$. -/
def semidirectOneEquivProd :
    (SemidirectProduct.toGroupExtension (1 : G →* MulAut Z)).Equiv (prod Z G) where
  toMulEquiv :=
    { toFun := fun x ↦ (x.right, x.left)
      invFun := fun x ↦ ⟨x.2, x.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ by ext <;> simp }
  inl_comm := by ext z <;> rfl
  rightHom_comm := by ext x; rfl

/-- Function-level unfolding of `GroupExtension.semidirectOneEquivProd`. -/
theorem semidirectOneEquivProd_def :
    (semidirectOneEquivProd Z G : Z ⋊[1] G → G × Z) = fun x ↦ (x.right, x.left) := by
  rfl

/-- Forward evaluation of `GroupExtension.semidirectOneEquivProd`. -/
@[simp, grind =]
theorem semidirectOneEquivProd_apply (x : Z ⋊[1] G) :
    semidirectOneEquivProd Z G x = (x.right, x.left) := by
  rfl

/-- Inverse evaluation of `GroupExtension.semidirectOneEquivProd`. -/
@[simp, grind =]
theorem semidirectOneEquivProd_symm_apply (x : G × Z) :
    (semidirectOneEquivProd Z G).symm x = ⟨x.2, x.1⟩ := by
  rfl

/-- The direct product extension `GroupExtension.prod` of $Z$ and $G$ is central if and only if
every pair of elements of $Z$ commutes. -/
theorem prod_isCentral_iff :
    (prod Z G).IsCentral ↔ ∀ z₁ z₂ : Z, z₁ * z₂ = z₂ * z₁ := by
  constructor
  · intro h z₁ z₂
    have hcomm := h.inl_mul_comm z₁ (1, z₂)
    exact (Prod.ext_iff.mp hcomm).2
  · intro hcomm x hx
    rcases hx with ⟨z, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro ⟨g, z'⟩
    ext <;> simp [hcomm z' z]

end DirectProductExtensions

section CommDirectProduct

variable (Z G : Type*) [CommGroup Z] [Group G]

/-- When $Z$ is commutative, the direct product extension `GroupExtension.prod` of $Z$ and $G$ is
central. -/
theorem isCentral_prod : (prod Z G).IsCentral :=
  (prod_isCentral_iff Z G).mpr mul_comm

end CommDirectProduct

section CentralityWitnesses

/-- Concrete satisfiability witness for `GroupExtension.IsCentral` on a nontrivial carrier. -/
theorem exists_isCentral :
    ∃ (E : Type) (_ : Group E) (_ : Nontrivial E)
      (S : GroupExtension (Multiplicative (ZMod 2)) E (Multiplicative (ZMod 2))),
      S.IsCentral :=
  ⟨Multiplicative (ZMod 2) × Multiplicative (ZMod 2), inferInstance, inferInstance,
    prod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)),
    isCentral_prod _ _⟩

/-- Non-tautology witness for `GroupExtension.IsCentral`: the direct product extension of
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ by the non-abelian symmetric group
`Equiv.Perm` on $\mathrm{Fin}\, 3$ is not central. -/
theorem not_isCentral_prod_perm_fin_three :
    ¬ (prod (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))).IsCentral := by
  rw [prod_isCentral_iff]
  intro hcomm
  have hswap := hcomm (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert hswap
  decide

/-- Existential non-tautology witness for `GroupExtension.IsCentral` on nontrivial groups. -/
theorem exists_not_isCentral :
    ∃ (Z E G : Type) (_ : Group Z) (_ : Group E) (_ : Group G)
      (_ : Nontrivial Z) (_ : Nontrivial E) (_ : Nontrivial G)
      (S : GroupExtension Z E G), ¬ S.IsCentral :=
  ⟨Equiv.Perm (Fin 3), Multiplicative (ZMod 2) × Equiv.Perm (Fin 3), Multiplicative (ZMod 2),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    prod _ _, not_isCentral_prod_perm_fin_three⟩

end CentralityWitnesses

end GroupExtension

namespace groupCohomology

section AntisymCup

variable {Γ A : Type*} [AddCommGroup A]

/-- The antisymmetrization $A(c) : \Gamma \to \Gamma \to A$ of a $2$-cochain
$c : \Gamma \to \Gamma \to A$, defined by
$A(c)(\sigma, \tau) = c(\sigma, \tau) - c(\tau, \sigma)$. -/
def antisymCup (c : Γ → Γ → A) (σ τ : Γ) : A := c σ τ - c τ σ

/-- Function-level unfolding of `groupCohomology.antisymCup`. -/
lemma antisymCup_def (c : Γ → Γ → A) :
    antisymCup c = fun σ τ ↦ c σ τ - c τ σ := by
  rfl

/-- Pointwise evaluation of `groupCohomology.antisymCup`. -/
@[simp, grind =]
lemma antisymCup_apply (c : Γ → Γ → A) (σ τ : Γ) :
    antisymCup c σ τ = c σ τ - c τ σ := by
  rfl

/-- The antisymmetrized pairing `groupCohomology.antisymCup` vanishes on the diagonal
$(\sigma, \sigma)$. -/
lemma antisymCup_self (c : Γ → Γ → A) (σ : Γ) :
    antisymCup c σ σ = 0 := sub_self (c σ σ)

/-- `groupCohomology.antisymCup` is alternating under swapping $\sigma$ and $\tau$. -/
lemma antisymCup_swap (c : Γ → Γ → A) (σ τ : Γ) :
    antisymCup c τ σ = -antisymCup c σ τ := (neg_sub (c σ τ) (c τ σ)).symm

end AntisymCup

section TwoCocyclesAddCommMonoid

variable {Γ A : Type*} [Mul Γ] [AddCommMonoid A]

/-- A curried $2$-cochain $c : \Gamma \to \Gamma \to A$ into an additive commutative monoid $A$ is
an *inhomogeneous $2$-cocycle* (for the trivial $\Gamma$-action on $A$) if
$c(\sigma, \tau) + c(\sigma\tau, \gamma) = c(\tau, \gamma) + c(\sigma, \tau\gamma)$ for all
$\sigma, \tau, \gamma \in \Gamma$. -/
def IsTwoCocycle (c : Γ → Γ → A) : Prop :=
  ∀ σ τ γ : Γ, c σ τ + c (σ * τ) γ = c τ γ + c σ (τ * γ)

/-- Unfolding characterization of `groupCohomology.IsTwoCocycle`. -/
@[simp, grind =]
lemma isTwoCocycle_iff (c : Γ → Γ → A) :
    IsTwoCocycle c ↔ ∀ σ τ γ : Γ, c σ τ + c (σ * τ) γ = c τ γ + c σ (τ * γ) := by
  rfl

/-- The zero $2$-cochain is an inhomogeneous $2$-cocycle. -/
lemma isTwoCocycle_zero : IsTwoCocycle (0 : Γ → Γ → A) := fun _ _ _ ↦ by simp

/-- The sum of two inhomogeneous $2$-cocycles is an inhomogeneous $2$-cocycle. -/
lemma IsTwoCocycle.add {c₁ c₂ : Γ → Γ → A} (hc₁ : IsTwoCocycle c₁) (hc₂ : IsTwoCocycle c₂) :
    IsTwoCocycle (c₁ + c₂) := fun σ τ γ ↦ by
  simp only [Pi.add_apply]
  calc c₁ σ τ + c₂ σ τ + (c₁ (σ * τ) γ + c₂ (σ * τ) γ)
      = (c₁ σ τ + c₁ (σ * τ) γ) + (c₂ σ τ + c₂ (σ * τ) γ) := add_add_add_comm _ _ _ _
    _ = (c₁ τ γ + c₁ σ (τ * γ)) + (c₂ τ γ + c₂ σ (τ * γ)) := by rw [hc₁ σ τ γ, hc₂ σ τ γ]
    _ = c₁ τ γ + c₂ τ γ + (c₁ σ (τ * γ) + c₂ σ (τ * γ)) := add_add_add_comm _ _ _ _

end TwoCocyclesAddCommMonoid

section TwoCocyclesAndCoboundaries

variable {Γ A : Type*} [Mul Γ] [AddCommGroup A]

/-- The negation of an inhomogeneous $2$-cocycle is an inhomogeneous $2$-cocycle. -/
lemma IsTwoCocycle.neg {c : Γ → Γ → A} (hc : IsTwoCocycle c) :
    IsTwoCocycle (-c) := fun σ τ γ ↦ by
  simp only [Pi.neg_apply, ← neg_add_rev, add_comm (c (σ * τ) γ), add_comm (c σ (τ * γ)), hc σ τ γ]

/-- The difference of two inhomogeneous $2$-cocycles is an inhomogeneous $2$-cocycle. -/
lemma IsTwoCocycle.sub {c₁ c₂ : Γ → Γ → A} (hc₁ : IsTwoCocycle c₁) (hc₂ : IsTwoCocycle c₂) :
    IsTwoCocycle (c₁ - c₂) := by
  rw [sub_eq_add_neg]
  exact hc₁.add hc₂.neg

/-- The inhomogeneous $1$-cochain coboundary $d\rho : \Gamma \to \Gamma \to A$ of a $1$-cochain
$\rho : \Gamma \to A$ on a multiplicative carrier $\Gamma$ into an additive commutative group
$A$, defined by $(d\rho)(\sigma, \tau) = \rho(\sigma\tau) - \rho(\sigma) - \rho(\tau)$. -/
def coboundary (ρ : Γ → A) (σ τ : Γ) : A := ρ (σ * τ) - ρ σ - ρ τ

/-- Function-level unfolding of `groupCohomology.coboundary`. -/
lemma coboundary_def (ρ : Γ → A) :
    coboundary ρ = fun σ τ ↦ ρ (σ * τ) - ρ σ - ρ τ := by
  rfl

/-- Pointwise evaluation of `groupCohomology.coboundary`. -/
@[simp, grind =]
lemma coboundary_apply (ρ : Γ → A) (σ τ : Γ) :
    coboundary ρ σ τ = ρ (σ * τ) - ρ σ - ρ τ := by
  rfl

/-- The coboundary of the zero $1$-cochain vanishes identically. -/
@[simp]
lemma coboundary_zero : coboundary (0 : Γ → A) = 0 := by ext σ τ; simp [coboundary]

/-- The coboundary operator `groupCohomology.coboundary` is additive in the $1$-cochain $\rho$. -/
lemma coboundary_add (ρ₁ ρ₂ : Γ → A) (σ τ : Γ) :
    coboundary (ρ₁ + ρ₂) σ τ = coboundary ρ₁ σ τ + coboundary ρ₂ σ τ := by
  simp only [coboundary_apply, Pi.add_apply]; abel

/-- The coboundary operator `groupCohomology.coboundary` commutes with negation of $\rho$. -/
lemma coboundary_neg (ρ : Γ → A) (σ τ : Γ) :
    coboundary (-ρ) σ τ = -coboundary ρ σ τ := by
  simp only [coboundary_apply, Pi.neg_apply]; abel

/-- The coboundary operator `groupCohomology.coboundary` preserves subtraction of $1$-cochains. -/
lemma coboundary_sub (ρ₁ ρ₂ : Γ → A) (σ τ : Γ) :
    coboundary (ρ₁ - ρ₂) σ τ = coboundary ρ₁ σ τ - coboundary ρ₂ σ τ := by
  simp only [coboundary_apply, Pi.sub_apply]; abel

/-- If $\chi : \Gamma \to A$ satisfies $\chi(\sigma\tau) = \chi(\sigma) + \chi(\tau)$ for all
$\sigma, \tau \in \Gamma$, then its coboundary $d\chi$ is identically zero. -/
lemma coboundary_eq_zero_of_map_mul {χ : Γ → A}
    (hχ : ∀ σ τ : Γ, χ (σ * τ) = χ σ + χ τ) : coboundary χ = 0 := by
  ext σ τ; simp only [coboundary_apply, hχ σ τ, Pi.zero_apply]; abel

/-- Adding a map $\chi : \Gamma \to A$ satisfying $\chi(\sigma\tau) = \chi(\sigma) + \chi(\tau)$ to
a $1$-cochain $\rho : \Gamma \to A$ leaves its coboundary unchanged. -/
lemma coboundary_add_of_map_mul (ρ : Γ → A) {χ : Γ → A}
    (hχ : ∀ σ τ : Γ, χ (σ * τ) = χ σ + χ τ) : coboundary (ρ + χ) = coboundary ρ := by
  ext σ τ
  rw [coboundary_add, coboundary_eq_zero_of_map_mul hχ, Pi.zero_apply, Pi.zero_apply, add_zero]

/-- Characterization of when `groupCohomology.coboundary` at $\rho$ equals $c$ via
$\rho(\sigma\tau) = \rho(\sigma) + \rho(\tau) + c(\sigma, \tau)$. -/
lemma coboundary_eq_iff (ρ : Γ → A) (c : Γ → Γ → A) :
    coboundary ρ = c ↔ ∀ σ τ : Γ, ρ (σ * τ) = ρ σ + ρ τ + c σ τ := by
  refine ⟨fun h σ τ ↦ ?_, fun h ↦ ?_⟩
  · have hστ := congrFun (congrFun h σ) τ
    simp only [coboundary_apply] at hστ; rw [← hστ]; abel
  · ext σ τ; simp only [coboundary_apply, h σ τ]; abel

/-- A $2$-cochain $c : \Gamma \to \Gamma \to A$ is an *inhomogeneous $2$-coboundary* if there
exists a $1$-cochain $\rho : \Gamma \to A$ whose `groupCohomology.coboundary` equals $c$. -/
def IsCoboundary (c : Γ → Γ → A) : Prop := ∃ ρ : Γ → A, coboundary ρ = c

/-- Unfolding characterization of `groupCohomology.IsCoboundary`. -/
@[simp, grind =]
lemma isCoboundary_iff (c : Γ → Γ → A) :
    IsCoboundary c ↔ ∃ ρ : Γ → A, coboundary ρ = c := by
  rfl

/-- Every explicit coboundary via `groupCohomology.coboundary` satisfies
`groupCohomology.IsCoboundary`. -/
lemma isCoboundary_coboundary (ρ : Γ → A) : IsCoboundary (coboundary ρ) := ⟨ρ, rfl⟩

/-- The zero $2$-cochain is a $2$-coboundary. -/
lemma isCoboundary_zero : IsCoboundary (0 : Γ → Γ → A) := ⟨0, coboundary_zero⟩

/-- If $c$ is a $2$-coboundary, then $-c$ is also a $2$-coboundary. -/
lemma IsCoboundary.neg {c : Γ → Γ → A} (hc : IsCoboundary c) :
    IsCoboundary (-c) := by
  rcases hc with ⟨ρ, rfl⟩; refine ⟨-ρ, ?_⟩; ext σ τ; exact coboundary_neg ρ σ τ

/-- A $2$-cochain $c$ is a $2$-coboundary if and only if $-c$ is a $2$-coboundary. -/
lemma isCoboundary_neg_iff (c : Γ → Γ → A) :
    IsCoboundary (-c) ↔ IsCoboundary c :=
  ⟨fun h ↦ by simpa using h.neg, IsCoboundary.neg⟩

/-- If $c_1$ and $c_2$ are $2$-coboundaries, then $c_1 + c_2$ is a $2$-coboundary. -/
lemma IsCoboundary.add {c₁ c₂ : Γ → Γ → A}
    (hc₁ : IsCoboundary c₁) (hc₂ : IsCoboundary c₂) : IsCoboundary (c₁ + c₂) := by
  rcases hc₁ with ⟨ρ₁, rfl⟩; rcases hc₂ with ⟨ρ₂, rfl⟩
  refine ⟨ρ₁ + ρ₂, ?_⟩; ext σ τ; exact coboundary_add ρ₁ ρ₂ σ τ

/-- If $c_1$ and $c_2$ are $2$-coboundaries, then $c_1 - c_2$ is a $2$-coboundary. -/
lemma IsCoboundary.sub {c₁ c₂ : Γ → Γ → A}
    (hc₁ : IsCoboundary c₁) (hc₂ : IsCoboundary c₂) : IsCoboundary (c₁ - c₂) := by
  rw [sub_eq_add_neg]; exact hc₁.add hc₂.neg

/-- For any $1$-cochain $\rho : \Gamma \to A$ and commuting elements $\sigma, \tau \in \Gamma$
($\sigma\tau = \tau\sigma$), the antisymmetrized coboundary vanishes at $(\sigma, \tau)$. -/
lemma antisymCup_coboundary_of_comm (ρ : Γ → A) {σ τ : Γ} (hcomm : σ * τ = τ * σ) :
    antisymCup (coboundary ρ) σ τ = 0 := by
  simp only [antisymCup_apply, coboundary_apply, hcomm]; abel

/-- If $c : \Gamma \to \Gamma \to A$ is a $2$-coboundary and $\sigma, \tau \in \Gamma$ commute,
then `groupCohomology.antisymCup` vanishes on $c$ at $(\sigma, \tau)$. -/
lemma antisymCup_eq_zero_of_isCoboundary {c : Γ → Γ → A} (hc : IsCoboundary c)
    {σ τ : Γ} (hcomm : σ * τ = τ * σ) : antisymCup c σ τ = 0 := by
  rcases hc with ⟨ρ, rfl⟩; exact antisymCup_coboundary_of_comm ρ hcomm

/-- Cohomological obstruction to being a $2$-coboundary: if $\sigma, \tau \in \Gamma$ commute and
`groupCohomology.antisymCup` is nonzero on $c$ at $(\sigma, \tau)$, then $c$ is not a
$2$-coboundary. -/
lemma not_isCoboundary_of_antisymCup_ne_zero {c : Γ → Γ → A} {σ τ : Γ}
    (hcomm : σ * τ = τ * σ) (hne : antisymCup c σ τ ≠ 0) : ¬ IsCoboundary c :=
  fun hc ↦ hne (antisymCup_eq_zero_of_isCoboundary hc hcomm)

/-- Under any trivial $\Gamma$-action on $A$ ($\forall g\, a,\, g \bullet a = a$), the uncurried
predicate `groupCohomology.IsCocycle₂` on `Function.uncurry` of $c$ is equivalent to
`groupCohomology.IsTwoCocycle` on $c$. -/
theorem isCocycle₂_uncurry_iff_isTwoCocycle [SMul Γ A] (htriv : ∀ (g : Γ) (a : A), g • a = a)
    (c : Γ → Γ → A) :
    groupCohomology.IsCocycle₂ (Function.uncurry c) ↔ IsTwoCocycle c := by
  simp only [groupCohomology.IsCocycle₂, isTwoCocycle_iff, Function.uncurry_apply_pair, htriv,
    add_comm]

/-- Under any trivial $\Gamma$-action on $A$ ($\forall g\, a,\, g \bullet a = a$), the uncurried
predicate `groupCohomology.IsCoboundary₂` on `Function.uncurry` of $c$ is equivalent to
`groupCohomology.IsCoboundary` on $c$. -/
theorem isCoboundary₂_uncurry_iff_isCoboundary [SMul Γ A] (htriv : ∀ (g : Γ) (a : A), g • a = a)
    (c : Γ → Γ → A) :
    groupCohomology.IsCoboundary₂ (Function.uncurry c) ↔ IsCoboundary c := by
  simp only [groupCohomology.IsCoboundary₂, isCoboundary_iff, Function.uncurry_apply_pair, htriv]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, funext fun σ ↦ funext fun τ ↦ ?_⟩,
    fun ⟨ρ, hρ⟩ ↦ ⟨-ρ, fun σ τ ↦ ?_⟩⟩
  · specialize hx σ τ
    simp only [coboundary_apply, Pi.neg_apply]
    rw [← hx]
    abel
  · subst hρ
    simp only [coboundary_apply, Pi.neg_apply]
    abel

end TwoCocyclesAndCoboundaries

section SemigroupCoboundaries

variable {Γ A : Type*} [Semigroup Γ] [AddCommGroup A]

/-- In any semigroup $\Gamma$, every coboundary $d\rho$ is an inhomogeneous $2$-cocycle. -/
lemma isTwoCocycle_coboundary (ρ : Γ → A) :
    IsTwoCocycle (coboundary ρ) := fun σ τ γ ↦ by
  simp only [coboundary_apply, mul_assoc]; abel

/-- In any semigroup $\Gamma$, every $2$-coboundary is an inhomogeneous $2$-cocycle. -/
lemma IsCoboundary.isTwoCocycle {c : Γ → Γ → A} (hc : IsCoboundary c) :
    IsTwoCocycle c := by
  rcases hc with ⟨ρ, rfl⟩; exact isTwoCocycle_coboundary ρ

end SemigroupCoboundaries

section MonoidPullback

variable {Γ H : Type*} [Monoid Γ] [Monoid H]

/-- Pulling back an inhomogeneous $2$-cocycle $c : \Gamma \to \Gamma \to A$ along a monoid
homomorphism $f : H \to* \Gamma$ yields an inhomogeneous $2$-cocycle on $H$. -/
lemma IsTwoCocycle.comp_hom {A : Type*} [AddCommMonoid A] {c : Γ → Γ → A} (hc : IsTwoCocycle c)
    (f : H →* Γ) :
    IsTwoCocycle (fun x y : H ↦ c (f x) (f y)) :=
  fun x y z ↦ by simpa only [map_mul] using hc (f x) (f y) (f z)

/-- Twisting a $1$-cochain $\rho : \Gamma \to A$ by a monoid homomorphism
$\chi : \Gamma \to* \mathrm{Multiplicative}(A)$ preserves its coboundary. -/
@[simp]
lemma coboundary_add_toAdd_hom {A : Type*} [AddCommGroup A] (ρ : Γ → A)
    (χ : Γ →* Multiplicative A) :
    coboundary (ρ + fun σ ↦ Multiplicative.toAdd (χ σ)) = coboundary ρ :=
  coboundary_add_of_map_mul ρ (fun σ τ ↦ by simp [map_mul])

/-- Pulling back a $2$-coboundary $c : \Gamma \to \Gamma \to A$ along a monoid homomorphism
$f : H \to* \Gamma$ yields a $2$-coboundary on $H$. -/
lemma IsCoboundary.comp_hom {A : Type*} [AddCommGroup A] {c : Γ → Γ → A} (hc : IsCoboundary c)
    (f : H →* Γ) :
    IsCoboundary (fun x y : H ↦ c (f x) (f y)) := by
  rcases hc with ⟨ρ, rfl⟩; refine ⟨fun x ↦ ρ (f x), ?_⟩; ext x y; simp [coboundary_apply, map_mul]

end MonoidPullback

section TrivialRepresentationBridges

universe u

variable {k Γ A : Type u} [CommRing k] [Group Γ] [AddCommGroup A] [Module k A]

/-- Evaluating the first inhomogeneous differential `groupCohomology.d₁₂` on the trivial
representation `Rep.trivial` of $\Gamma$ on $A$ at a $1$-cochain $\rho : \Gamma \to A$ and
$(\sigma, \tau)$ gives $-\mathrm{coboundary}(\rho)(\sigma, \tau)$. -/
theorem d₁₂_trivial_apply (ρ : Γ → A) (σ τ : Γ) :
    (groupCohomology.d₁₂ (Rep.trivial k Γ A)).hom ρ (σ, τ) = -coboundary ρ σ τ := by
  simp only [groupCohomology.d₁₂_hom_apply, Representation.trivial_apply, coboundary_apply]
  abel

/-- Evaluating `groupCohomology.d₁₂` for `Rep.trivial` on $-\rho$ recovers `Function.uncurry` of
`groupCohomology.coboundary` at $\rho$. -/
theorem d₁₂_trivial_neg (ρ : Γ → A) :
    (groupCohomology.d₁₂ (Rep.trivial k Γ A)).hom (-ρ) = Function.uncurry (coboundary ρ) := by
  ext ⟨σ, τ⟩
  rw [map_neg, Pi.neg_apply, d₁₂_trivial_apply, neg_neg, Function.uncurry_apply_pair]

/-- For the trivial representation `Rep.trivial` of $\Gamma$ on $A$, membership of
`Function.uncurry` of $c$ in `groupCohomology.cocycles₂` is equivalent to
`groupCohomology.IsTwoCocycle` on $c$. -/
theorem mem_cocycles₂_trivial_iff_isTwoCocycle (c : Γ → Γ → A) :
    Function.uncurry c ∈ groupCohomology.cocycles₂ (Rep.trivial k Γ A) ↔ IsTwoCocycle c := by
  simp [groupCohomology.mem_cocycles₂_iff, isTwoCocycle_iff, add_comm]

/-- For the trivial representation `Rep.trivial` of $\Gamma$ on $A$, membership of
`Function.uncurry` of $c$ in `groupCohomology.coboundaries₂` is equivalent to
`groupCohomology.IsCoboundary` on $c$. -/
theorem mem_coboundaries₂_trivial_iff_isCoboundary (c : Γ → Γ → A) :
    Function.uncurry c ∈ groupCohomology.coboundaries₂ (Rep.trivial k Γ A) ↔ IsCoboundary c := by
  rw [groupCohomology.coboundaries₂, LinearMap.mem_range, isCoboundary_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, funext fun σ ↦ funext fun τ ↦ ?_⟩,
    fun ⟨ρ, hρ⟩ ↦ ⟨-ρ, ?_⟩⟩
  · have hστ := congrFun hx (σ, τ)
    rw [d₁₂_trivial_apply, Function.uncurry_apply_pair] at hστ
    rw [coboundary_neg, hστ]
  · subst hρ
    exact d₁₂_trivial_neg ρ

end TrivialRepresentationBridges

section CharacterCupSemiring

variable {Γ H R : Type*} [Monoid Γ] [Monoid H] [Semiring R]

/-- The bilinear character cup-product $2$-cochain $c_{\chi, \psi} : \Gamma \to \Gamma \to R$ of
two homomorphisms $\chi, \psi : \Gamma \to* \mathrm{Multiplicative}(R)$ into a semiring $R$,
defined by $(\sigma, \tau) \mapsto \mathrm{toAdd}(\chi(\sigma)) \cdot \mathrm{toAdd}(\psi(\tau))$.
-/
def cupCocycle (χ ψ : Γ →* Multiplicative R) (σ τ : Γ) : R :=
  Multiplicative.toAdd (χ σ) * Multiplicative.toAdd (ψ τ)

/-- Function-level unfolding of `groupCohomology.cupCocycle`. -/
lemma cupCocycle_def (χ ψ : Γ →* Multiplicative R) :
    cupCocycle χ ψ = fun σ τ ↦ Multiplicative.toAdd (χ σ) * Multiplicative.toAdd (ψ τ) := by
  rfl

/-- Pointwise evaluation of `groupCohomology.cupCocycle`. -/
@[simp, grind =]
lemma cupCocycle_apply (χ ψ : Γ →* Multiplicative R) (σ τ : Γ) :
    cupCocycle χ ψ σ τ = Multiplicative.toAdd (χ σ) * Multiplicative.toAdd (ψ τ) := by
  rfl

/-- `groupCohomology.cupCocycle` vanishes when its first argument is $1$. -/
lemma cupCocycle_one_left (χ ψ : Γ →* Multiplicative R) (τ : Γ) :
    cupCocycle χ ψ 1 τ = 0 := by simp [cupCocycle_apply]

/-- `groupCohomology.cupCocycle` vanishes when its second argument is $1$. -/
lemma cupCocycle_one_right (χ ψ : Γ →* Multiplicative R) (σ : Γ) :
    cupCocycle χ ψ σ 1 = 0 := by simp [cupCocycle_apply]

/-- `groupCohomology.cupCocycle` is additive in its first argument. -/
lemma cupCocycle_mul_left (χ ψ : Γ →* Multiplicative R) (σ₁ σ₂ τ : Γ) :
    cupCocycle χ ψ (σ₁ * σ₂) τ = cupCocycle χ ψ σ₁ τ + cupCocycle χ ψ σ₂ τ := by
  simp only [cupCocycle_apply, map_mul, toAdd_mul, add_mul]

/-- `groupCohomology.cupCocycle` is additive in its second argument. -/
lemma cupCocycle_mul_right (χ ψ : Γ →* Multiplicative R) (σ τ₁ τ₂ : Γ) :
    cupCocycle χ ψ σ (τ₁ * τ₂) = cupCocycle χ ψ σ τ₁ + cupCocycle χ ψ σ τ₂ := by
  simp only [cupCocycle_apply, map_mul, toAdd_mul, mul_add]

/-- For any two homomorphisms $\chi, \psi : \Gamma \to* \mathrm{Multiplicative}(R)$ into a
semiring $R$, the bilinear cup-product `groupCohomology.cupCocycle` of $\chi$ and $\psi$ is an
inhomogeneous $2$-cocycle. -/
lemma isTwoCocycle_cupCocycle (χ ψ : Γ →* Multiplicative R) :
    IsTwoCocycle (cupCocycle χ ψ) := fun σ τ γ ↦ by
  simp only [cupCocycle_apply, map_mul, toAdd_mul, add_mul, mul_add]
  rw [← add_assoc, add_comm (Multiplicative.toAdd (χ τ) * Multiplicative.toAdd (ψ γ))]

/-- Pulling back `groupCohomology.cupCocycle` of $\chi$ and $\psi$ along a monoid homomorphism
$f : H \to* \Gamma$ agrees with `groupCohomology.cupCocycle` of $\chi \circ f$ and $\psi \circ f$.
-/
lemma cupCocycle_comp_hom (χ ψ : Γ →* Multiplicative R) (f : H →* Γ) (x y : H) :
    cupCocycle χ ψ (f x) (f y) = cupCocycle (χ.comp f) (ψ.comp f) x y := by
  rfl

end CharacterCupSemiring

section CharacterCupAntisym

variable {Γ R : Type*} [Monoid Γ]

/-- Explicit formula for the antisymmetrization `groupCohomology.antisymCup` of a character cup
product `groupCohomology.cupCocycle` valued in a ring $R$. -/
lemma antisymCup_cupCocycle_apply [Ring R] (χ ψ : Γ →* Multiplicative R) (σ τ : Γ) :
    antisymCup (cupCocycle χ ψ) σ τ =
      Multiplicative.toAdd (χ σ) * Multiplicative.toAdd (ψ τ) -
        Multiplicative.toAdd (χ τ) * Multiplicative.toAdd (ψ σ) := by
  rfl

/-- Over a commutative ring $R$, the antisymmetrized cup-product of a character
$\chi : \Gamma \to* \mathrm{Multiplicative}(R)$ with itself vanishes identically. -/
lemma antisymCup_cupCocycle_self [CommRing R] (χ : Γ →* Multiplicative R) (σ τ : Γ) :
    antisymCup (cupCocycle χ χ) σ τ = 0 := by
  simp only [antisymCup_cupCocycle_apply]; ring

end CharacterCupAntisym

section CyclicCocycleWitnesses

/-- On $\Gamma = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, the coboundary of the indicator
$1$-cochain of $1$ is nonzero. -/
lemma coboundary_ite_one_ne_zero :
    coboundary (fun σ : Multiplicative (ZMod 3) ↦ if σ = 1 then (1 : ZMod 3) else 0) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h 1) 1
  simp only [coboundary_apply, mul_one, ↓reduceIte, Pi.zero_apply] at h1
  revert h1; decide

/-- Concrete satisfiability witness for `groupCohomology.IsCoboundary` via a nonzero coboundary on
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$. -/
lemma exists_isCoboundary :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (c : Γ → Γ → ZMod 3) (_ : c ≠ 0),
      IsCoboundary c :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance,
    coboundary (fun σ ↦ if σ = 1 then 1 else 0), coboundary_ite_one_ne_zero,
    isCoboundary_coboundary _⟩

/-- Non-tautology witness for `groupCohomology.IsTwoCocycle`: on
$\Gamma = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, the indicator $2$-cochain taking value
$1$ at $(1, \mathrm{ofAdd}(1))$ and $0$ otherwise is not a $2$-cocycle. -/
lemma not_isTwoCocycle_indicator :
    ¬ IsTwoCocycle (fun (σ τ : Multiplicative (ZMod 3)) ↦
      if σ = 1 ∧ τ = Multiplicative.ofAdd 1 then (1 : ZMod 3) else 0) := by
  intro hc
  have h := hc 1 1 (Multiplicative.ofAdd 1)
  have hne : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by decide
  simp only [one_mul, true_and, hne, ite_false, ite_true, zero_add] at h
  revert h; decide

/-- Existential non-tautology witness for `groupCohomology.IsTwoCocycle`. -/
lemma exists_not_isTwoCocycle :
    ∃ (c : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ZMod 3), ¬ IsTwoCocycle c :=
  ⟨_, not_isTwoCocycle_indicator⟩

/-- Non-tautology witness for `groupCohomology.IsCoboundary` on
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$. -/
lemma not_isCoboundary_indicator :
    ¬ IsCoboundary (fun (σ τ : Multiplicative (ZMod 3)) ↦
      if σ = 1 ∧ τ = Multiplicative.ofAdd 1 then (1 : ZMod 3) else 0) :=
  fun hc ↦ not_isTwoCocycle_indicator hc.isTwoCocycle

/-- Existential non-tautology witness for `groupCohomology.IsCoboundary`. -/
lemma exists_not_isCoboundary :
    ∃ (c : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → ZMod 3), ¬ IsCoboundary c :=
  ⟨_, not_isCoboundary_indicator⟩

/-- On $\Gamma = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, the cup cocycle of the identity
character with itself is nonzero. -/
lemma cupCocycle_id_ne_zero :
    cupCocycle (MonoidHom.id (Multiplicative (ZMod 3)))
      (MonoidHom.id (Multiplicative (ZMod 3))) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)
  simp only [cupCocycle_apply, MonoidHom.id_apply, toAdd_ofAdd, Pi.zero_apply] at h1
  revert h1; decide

/-- Concrete satisfiability witness for `groupCohomology.IsTwoCocycle` via a nonzero character cup
cocycle on $\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$. -/
lemma exists_isTwoCocycle :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Nontrivial Γ) (c : Γ → Γ → ZMod 3) (_ : c ≠ 0),
      IsTwoCocycle c :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance,
    cupCocycle (MonoidHom.id _) (MonoidHom.id _), cupCocycle_id_ne_zero,
    isTwoCocycle_cupCocycle _ _⟩

end CyclicCocycleWitnesses

end groupCohomology

end
