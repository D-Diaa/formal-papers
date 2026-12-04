module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.GroupAlgGeom.Zariski
public import TauCeti.GroupTheory.LimitGroup.MarkedGroup
public import TauCeti.GroupTheory.LimitGroup.ResiduallyFree

import PaperLib.GroupTheory.FreeGroup.GroupAlgGeom.RadicalIdeal
import Mathlib.Algebra.Group.ULift
import TauCeti.GroupTheory.GroupAlgGeom.Irreducible.Components
import TauCeti.GroupTheory.GroupAlgGeom.Separated
import TauCeti.GroupTheory.LimitGroup.Characterization

/-!
# Free Residuals, Irreducible Coordinate Groups, and Finite Limit-Quotient Factorization

This module connects residually free groups and limit groups to coefficient-free affine algebraic
geometry over the rank-two free group $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ (modeled via the
trivial coefficient homomorphism `1 : Unit →* FreeGroup (Fin 2)` on `GX Unit (Fin n)`) and derives
the Makanin–Razborov / Baumslag–Myasnikov–Remeslennikov universal finite limit-quotient
factorization theorem for arbitrary finitely generated groups.

1. **The free residual and residually free reflection**: for any group $G$, `freeResidual G` is the
   normal subgroup $\bigcap_{\varphi : G \to^* F_2} \ker(\varphi) \trianglelefteq G$, with quotient
   reflection `ResFreeQuotient G = G ⧸ freeResidual G` and projection `mkFreeResidual G`. An
   element lies in `freeResidual G` if and only if it vanishes under every homomorphism into every
   free group; `ResFreeQuotient G` is residually free and universally factors every homomorphism
   from $G$ into any residually free group $H$.
2. **Coordinate-group characterizations over $F_2$**: over trivial coefficients
   `1 : Unit →* FreeGroup (Fin 2)`, every coordinate group `CoordGroup 1 S` on `Fin n` has nonempty
   solution locus (containing `1`), is finitely generated and residually free, and is a limit group
   if and only if `V 1 S` is Zariski-irreducible. Consequently, a group is finitely generated and
   residually free (respectively, a limit group) if and only if it is isomorphic to the coordinate
   group of a finite system of equations (respectively, with Zariski-irreducible solution locus).
3. **Makanin–Razborov / BMR finite limit-quotient factorization**: every finitely generated group
   $G$ admits finitely many ($m \ge 1$) pairwise incomparable normal subgroups $P_1, \dots, P_m$
   with limit-group quotients $G / P_i$, intersection
   $\bigcap_{i=1}^m P_i = \mathrm{freeResidual}(G)$,
   and universal factorization of every homomorphism $G \to^* H$ into any fully residually free
   group $H$ through some $G / P_i$. As a corollary, a finitely generated group is residually free
   if and only if it embeds into a finite direct product of limit groups, whereas
   $\mathrm{id}_{F_2 \times \mathbb{Z}}$ witnesses sharpness of full residual freeness of $H$.

## Main declarations

* `LimitGroup.freeResidual`: the normal subgroup
  `⨅ φ : G →* FreeGroup (Fin 2), φ.ker` of a group `G`.
* `LimitGroup.ResFreeQuotient`, `LimitGroup.mkFreeResidual`: the maximum residually
  free quotient `G ⧸ freeResidual G` and its canonical projection `G →* ResFreeQuotient G`.
* `LimitGroup.isResiduallyFree_resFreeQuotient`,
  `LimitGroup.liftFreeResidual`, `LimitGroup.resFreeQuotientHomEquiv`: residual
  freeness and universal reflection property of `ResFreeQuotient G`.
* `GroupAlgGeom.GX.unitEquivFreeGroup`: canonical isomorphism `GX Unit X ≃* FreeGroup X`.
* `LimitGroup.isLimitGroup_coordGroup_one_iff_isIrreducible`,
  `LimitGroup.fg_and_isResiduallyFree_iff_exists_finset_coordGroup`,
  `LimitGroup.isLimitGroup_iff_exists_finset_irreducible_coordGroup`: coordinate-group
  characterizations of finitely generated residually free groups and limit groups over `F₂`.
* `LimitGroup.exists_limitGroup_quotients_factorization`: Makanin–Razborov / BMR finite
  limit-quotient factorization for arbitrary finitely generated groups.
* `LimitGroup.isResiduallyFree_iff_exists_injective_pi_limitGroup`: finite limit-product
  embedding characterization of finitely generated residually free groups.
* `LimitGroup.not_exists_limitGroup_factorization_id_freeGroup_prod_int`: sharpness
  counterexample showing that `MonoidHom.id (FreeGroup (Fin 2) × Multiplicative ℤ)` does not factor
  through any limit group.
-/

public section

universe u v

namespace GroupAlgGeom.GX

/-- Canonical group isomorphism `{1}[X] ≃* FreeGroup X` over trivial `Unit` coefficients,
specializing `TauCeti.GroupAlgGeom.GX.equivFreeGroup` to `G = Unit`. -/
def unitEquivFreeGroup (X : Type*) : TauCeti.GroupAlgGeom.GX Unit X ≃* FreeGroup X :=
  TauCeti.GroupAlgGeom.GX.equivFreeGroup Unit X

/-- Definitional expansion of `GroupAlgGeom.GX.unitEquivFreeGroup`. -/
theorem unitEquivFreeGroup_def (X : Type*) :
    unitEquivFreeGroup X = TauCeti.GroupAlgGeom.GX.equivFreeGroup Unit X := by
  rfl

/-- Applying `GroupAlgGeom.GX.unitEquivFreeGroup X` projects onto the free-group factor
`Monoid.Coprod.snd`. -/
@[simp, grind =]
theorem unitEquivFreeGroup_apply (X : Type*) (w : TauCeti.GroupAlgGeom.GX Unit X) :
    unitEquivFreeGroup X w = Monoid.Coprod.snd w :=
  TauCeti.GroupAlgGeom.GX.equivFreeGroup_apply w

/-- The inverse of `GroupAlgGeom.GX.unitEquivFreeGroup X` embeds `FreeGroup X` via
`Monoid.Coprod.inr`. -/
@[simp, grind =]
theorem unitEquivFreeGroup_symm_apply (X : Type*) (w : FreeGroup X) :
    (unitEquivFreeGroup X).symm w = Monoid.Coprod.inr w :=
  TauCeti.GroupAlgGeom.GX.equivFreeGroup_symm_apply w

end GroupAlgGeom.GX

namespace LimitGroup

open PaperLib.GroupAlgGeom TauCeti.GroupAlgGeom TauCeti.LimitGroup Monoid.Coprod Subgroup

/-! ### 1. The Free Residual and Maximum Residually Free Quotient -/

section FreeResidual

variable (G : Type u) [Group G]

/-- The *free residual* $\mathrm{Res}_{\mathrm{free}}(G)$ of a group $G$: the intersection of the
kernels of all group homomorphisms from $G$ to the rank-two free group `FreeGroup (Fin 2)`. -/
def freeResidual : Subgroup G :=
  ⨅ φ : G →* FreeGroup (Fin 2), φ.ker

/-- Definitional expansion of `freeResidual`. -/
theorem freeResidual_def :
    freeResidual G = ⨅ φ : G →* FreeGroup (Fin 2), φ.ker := by
  rfl

/-- The free residual of any group $G$ is a normal subgroup of $G$. -/
instance instNormalFreeResidual : (freeResidual G).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ inferInstance

variable {G}

/-- Membership criterion for `freeResidual G`: $g$ lies in the free residual if and only if
$\varphi(g) = 1$ for every homomorphism $\varphi : G \to^* \mathrm{FreeGroup}(\mathrm{Fin}\,2)$. -/
@[simp, grind =]
theorem mem_freeResidual_iff {g : G} :
    g ∈ freeResidual G ↔ ∀ φ : G →* FreeGroup (Fin 2), φ g = 1 := by
  simp [freeResidual_def, Subgroup.mem_iInf]

variable (G)

/-- The *residually free reflection* (maximum residually free quotient)
$G^{\mathrm{rf}} = G / \mathrm{Res}_{\mathrm{free}}(G)$ of a group $G$. -/
abbrev ResFreeQuotient : Type u :=
  G ⧸ freeResidual G

/-- The canonical quotient homomorphism $\pi_{\mathrm{rf}} : G \twoheadrightarrow G^{\mathrm{rf}}$
onto the residually free reflection. -/
def mkFreeResidual : G →* ResFreeQuotient G :=
  QuotientGroup.mk' (freeResidual G)

/-- Definitional expansion of `mkFreeResidual`. -/
theorem mkFreeResidual_def :
    mkFreeResidual G = QuotientGroup.mk' (freeResidual G) := by
  rfl

/-- Applying `mkFreeResidual G` sends $g \in G$ to its coset in `ResFreeQuotient G`. -/
@[simp, grind =]
theorem mkFreeResidual_apply (g : G) :
    mkFreeResidual G g = (g : ResFreeQuotient G) := by
  rfl

/-- The canonical projection `mkFreeResidual G : G →* ResFreeQuotient G` is surjective. -/
theorem mkFreeResidual_surjective : Function.Surjective (mkFreeResidual G) :=
  QuotientGroup.mk'_surjective (freeResidual G)

/-- The kernel of `mkFreeResidual G` is `freeResidual G`. -/
@[simp]
theorem ker_mkFreeResidual : (mkFreeResidual G).ker = freeResidual G :=
  QuotientGroup.ker_mk' (freeResidual G)

end FreeResidual

/-! ### 2. Universal Property of the Residually Free Reflection -/

section FreeResidualUniversal

variable {G : Type u} [Group G]

/-- An element $g \in G$ lies in `freeResidual G` if and only if $\varphi(g) = 1$ for every
indexing type `ι : Type u` and every homomorphism $\varphi : G \to^* \mathrm{FreeGroup}(\iota)$. -/
theorem mem_freeResidual_iff_forall_freeGroup {g : G} :
    g ∈ freeResidual G ↔ ∀ (ι : Type u) (φ : G →* FreeGroup ι), φ g = 1 := by
  rw [mem_freeResidual_iff]
  refine ⟨fun hg ι φ ↦ ?_, fun hg φ ↦ ?_⟩
  · by_contra hne
    obtain ⟨ψ, hψ⟩ := FreeGroup.exists_monoidHom_fin_two_forall_ne_one {φ g} (by simpa using hne)
    exact hψ (φ g) (Finset.mem_singleton_self _) (hg (ψ.comp φ))
  · let e := FreeGroup.freeGroupCongr (Equiv.ulift.{u}.symm : Fin 2 ≃ ULift.{u} (Fin 2))
    have h1 := hg (ULift.{u} (Fin 2)) (e.toMonoidHom.comp φ)
    exact e.injective (by simpa using h1)

/-- An element $g \in G$ lies in `freeResidual G` if and only if $\varphi(g) = 1$ for every free
group $F$ in universe `u` and every homomorphism $\varphi : G \to^* F$. -/
theorem mem_freeResidual_iff_forall_isFreeGroup {g : G} :
    g ∈ freeResidual G ↔ ∀ (F : Type u) [Group F] [IsFreeGroup F] (φ : G →* F), φ g = 1 := by
  rw [mem_freeResidual_iff_forall_freeGroup]
  refine ⟨fun hg F _ _ φ ↦ ?_, fun hg ι φ ↦ hg (FreeGroup ι) φ⟩
  have h1 := hg (IsFreeGroup.Generators F) ((IsFreeGroup.toFreeGroup F).toMonoidHom.comp φ)
  exact (IsFreeGroup.toFreeGroup F).injective (by simpa using h1)

/-- The free residual of $G$ is trivial if and only if $G$ is residually free. -/
@[simp]
theorem freeResidual_eq_bot_iff : freeResidual G = ⊥ ↔ IsResiduallyFree G := by
  rw [Subgroup.eq_bot_iff_forall, isResiduallyFree_iff_fin_two]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · by_contra! hall
    exact hg (h g (mem_freeResidual_iff.2 hall))
  · by_contra hne
    obtain ⟨φ, hφ⟩ := h g hne
    exact hφ (mem_freeResidual_iff.1 hg φ)

/-- The residually free reflection `ResFreeQuotient G` is a subsingleton if and only if
`freeResidual G = ⊤`. -/
theorem subsingleton_resFreeQuotient_iff :
    Subsingleton (ResFreeQuotient G) ↔ freeResidual G = ⊤ :=
  QuotientGroup.subsingleton_iff

/-- The residually free reflection `ResFreeQuotient G` is nontrivial if and only if
`freeResidual G ≠ ⊤`. -/
theorem nontrivial_resFreeQuotient_iff :
    Nontrivial (ResFreeQuotient G) ↔ freeResidual G ≠ ⊤ :=
  QuotientGroup.nontrivial_iff

variable (G) in
/-- For every group $G$, the residually free reflection `ResFreeQuotient G` is residually free. -/
theorem isResiduallyFree_resFreeQuotient :
    IsResiduallyFree (ResFreeQuotient G) := by
  rw [isResiduallyFree_iff_fin_two]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg : g ∉ freeResidual G := fun hmem ↦ hq ((QuotientGroup.eq_one_iff g).2 hmem)
  rw [mem_freeResidual_iff] at hg
  push Not at hg
  obtain ⟨φ, hφ⟩ := hg
  have hle : freeResidual G ≤ φ.ker := iInf_le (fun ψ : G →* FreeGroup (Fin 2) ↦ ψ.ker) φ
  exact ⟨QuotientGroup.lift (freeResidual G) φ hle, hφ⟩

variable (G) in
/-- If $G$ is finitely generated, then its residually free reflection `ResFreeQuotient G` is
finitely generated. -/
theorem fg_resFreeQuotient [Group.FG G] :
    Group.FG (ResFreeQuotient G) :=
  QuotientGroup.fg (freeResidual G)

section UniversalLift

variable {H : Type v} [Group H]

/-- Every homomorphism from $G$ into a residually free group $H$ kills `freeResidual G`. -/
theorem freeResidual_le_ker_of_isResiduallyFree (hH : IsResiduallyFree H) (f : G →* H) :
    freeResidual G ≤ f.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  by_contra hne
  obtain ⟨ψ, hψ⟩ := isResiduallyFree_iff_fin_two.1 hH (f g) hne
  exact hψ (mem_freeResidual_iff.1 hg (ψ.comp f))

/-- Universal descent of a homomorphism `f : G →* H` into a residually free group `H` to the
residually free reflection `ResFreeQuotient G →* H`. -/
def liftFreeResidual (hH : IsResiduallyFree H) (f : G →* H) : ResFreeQuotient G →* H :=
  QuotientGroup.lift (freeResidual G) f (freeResidual_le_ker_of_isResiduallyFree hH f)

/-- Definitional expansion of `liftFreeResidual`. -/
theorem liftFreeResidual_def (hH : IsResiduallyFree H) (f : G →* H) :
    liftFreeResidual hH f =
      QuotientGroup.lift (freeResidual G) f (freeResidual_le_ker_of_isResiduallyFree hH f) := by
  rfl

/-- Evaluating `liftFreeResidual hH f` on the coset of $g \in G$ recovers $f(g)$. -/
@[simp, grind =]
theorem liftFreeResidual_mk (hH : IsResiduallyFree H) (f : G →* H) (g : G) :
    liftFreeResidual hH f (g : ResFreeQuotient G) = f g := by
  rfl

/-- Precomposing `liftFreeResidual hH f` with `mkFreeResidual G` recovers $f$. -/
@[simp]
theorem liftFreeResidual_comp_mkFreeResidual (hH : IsResiduallyFree H) (f : G →* H) :
    (liftFreeResidual hH f).comp (mkFreeResidual G) = f := by
  exact MonoidHom.ext fun _ ↦ rfl

/-- Uniqueness of the reflection lift: any homomorphism `fBar : ResFreeQuotient G →* H` satisfying
`fBar.comp (mkFreeResidual G) = f` equals `liftFreeResidual hH f`. -/
theorem eq_liftFreeResidual_of_comp_eq (hH : IsResiduallyFree H) {f : G →* H}
    {fBar : ResFreeQuotient G →* H} (hf : fBar.comp (mkFreeResidual G) = f) :
    fBar = liftFreeResidual hH f := by
  refine MonoidHom.ext fun q ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact DFunLike.congr_fun hf g

/-- Lifting `fBar.comp (mkFreeResidual G)` back to `ResFreeQuotient G` recovers `fBar`. -/
@[simp]
theorem liftFreeResidual_comp_mkFreeResidual_self (hH : IsResiduallyFree H)
    (fBar : ResFreeQuotient G →* H) :
    liftFreeResidual hH (fBar.comp (mkFreeResidual G)) = fBar := by
  exact (eq_liftFreeResidual_of_comp_eq hH rfl).symm

/-- Universal property of the residually free reflection: for every residually free group $H$ and
every homomorphism $f : G \to^* H$, there exists a unique homomorphism
$\overline{f} : G^{\mathrm{rf}} \to^* H$ such that $\overline{f} \circ \pi_{\mathrm{rf}} = f$. -/
theorem existsUnique_monoidHom_comp_mkFreeResidual (hH : IsResiduallyFree H) (f : G →* H) :
    ∃! fBar : ResFreeQuotient G →* H, fBar.comp (mkFreeResidual G) = f :=
  ⟨liftFreeResidual hH f, liftFreeResidual_comp_mkFreeResidual hH f,
    fun _ hf ↦ eq_liftFreeResidual_of_comp_eq hH hf⟩

/-- Bundled adjunction equivalence `(ResFreeQuotient G →* H) ≃ (G →* H)` induced by precomposition
with `mkFreeResidual G` for any residually free target group $H$. -/
def resFreeQuotientHomEquiv (hH : IsResiduallyFree H) :
    (ResFreeQuotient G →* H) ≃ (G →* H) where
  toFun fBar := fBar.comp (mkFreeResidual G)
  invFun f := liftFreeResidual hH f
  left_inv fBar := liftFreeResidual_comp_mkFreeResidual_self hH fBar
  right_inv f := liftFreeResidual_comp_mkFreeResidual hH f

/-- Definitional expansion of `resFreeQuotientHomEquiv` on a homomorphism `fBar`. -/
@[simp, grind =]
theorem resFreeQuotientHomEquiv_apply (hH : IsResiduallyFree H) (fBar : ResFreeQuotient G →* H) :
    resFreeQuotientHomEquiv hH fBar = fBar.comp (mkFreeResidual G) := by
  rfl

/-- Applying the inverse of `resFreeQuotientHomEquiv hH` to $f$ yields `liftFreeResidual hH f`. -/
@[simp, grind =]
theorem resFreeQuotientHomEquiv_symm_apply (hH : IsResiduallyFree H) (f : G →* H) :
    (resFreeQuotientHomEquiv hH).symm f = liftFreeResidual hH f := by
  rfl

end UniversalLift

/-! #### Non-vacuity witnesses for `freeResidual` -/

/-- For the nontrivial finite cyclic group `Multiplicative (ZMod 2)`, every homomorphism into the
torsion-free group `FreeGroup (Fin 2)` is trivial, so `freeResidual (Multiplicative (ZMod 2)) = ⊤`.
-/
@[simp]
theorem freeResidual_multiplicative_zmod_two :
    freeResidual (Multiplicative (ZMod 2)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_freeResidual_iff]
  intro φ
  by_contra hne
  exact not_isOfFinOrder_of_isMulTorsionFree hne (φ.isOfFinOrder (isOfFinOrder_of_finite g))

/-- The free residual of the rank-two free group `FreeGroup (Fin 2)` is trivial (`⊥`). -/
@[simp]
theorem freeResidual_freeGroup_fin_two :
    freeResidual (FreeGroup (Fin 2)) = ⊥ :=
  freeResidual_eq_bot_iff.2 isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree

/-- Non-vacuity witness: in every universe `u`, there exists a nontrivial group whose free
residual is `⊤`. -/
theorem exists_nontrivial_freeResidual_eq_top :
    ∃ (G : Type u) (_ : Group G), Nontrivial G ∧ freeResidual G = ⊤ := by
  refine ⟨ULift.{u} (Multiplicative (ZMod 2)), inferInstance, inferInstance, ?_⟩
  rw [eq_top_iff]
  intro g _
  rw [mem_freeResidual_iff]
  intro φ
  by_contra hne
  exact not_isOfFinOrder_of_isMulTorsionFree hne (φ.isOfFinOrder (isOfFinOrder_of_finite g))

/-- Non-tautology witness: in every universe `u`, there exists a nontrivial group whose free
residual is `⊥`. -/
theorem exists_nontrivial_freeResidual_eq_bot :
    ∃ (G : Type u) (_ : Group G), Nontrivial G ∧ freeResidual G = ⊥ :=
  ⟨FreeGroup (ULift.{u} (Fin 2)), inferInstance, inferInstance,
    freeResidual_eq_bot_iff.2 isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree⟩

end FreeResidualUniversal

/-! ### 3. Coordinate-Group Characterizations over $F_2$ -/

section CoordinateCharacterization

/-- For every $n \in \mathbb{N}$, the free `Unit`-group `GX Unit (Fin n)` is finitely generated. -/
scoped instance instFGGXUnitFin (n : ℕ) : Group.FG (GX Unit (Fin n)) :=
  (isMulFG_congr (GroupAlgGeom.GX.unitEquivFreeGroup (Fin n)).symm).1 inferInstance

/-- Every coordinate group `CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S` in $n$ variables is
finitely generated. -/
theorem fg_coordGroup_one_fin (n : ℕ) (S : Set (GX Unit (Fin n))) :
    Group.FG (CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S) :=
  QuotientGroup.fg (Rad (1 : Unit →* FreeGroup (Fin 2)) S)

private theorem eval_one_one_eq_one (n : ℕ) :
    eval (1 : Unit →* FreeGroup (Fin 2)) (1 : Fin n → FreeGroup (Fin 2)) = 1 :=
  hom_ext (MonoidHom.ext fun _ ↦ by simp) (FreeGroup.ext_hom _ _ fun _ ↦ by simp)

/-- For every $n \in \mathbb{N}$ and every system `S : Set (GX Unit (Fin n))`, the constant-one
tuple `(1, …, 1)` solves `S` over trivial coefficients `1 : Unit →* FreeGroup (Fin 2)`. -/
theorem one_mem_V_one_freeGroup_fin_two {n : ℕ} (S : Set (GX Unit (Fin n))) :
    (1 : Fin n → FreeGroup (Fin 2)) ∈ V (1 : Unit →* FreeGroup (Fin 2)) S :=
  mem_V.2 fun w _ ↦ DFunLike.congr_fun (eval_one_one_eq_one n) w

/-- Every coefficient-free algebraic set `V (1 : Unit →* FreeGroup (Fin 2)) S` in $F_2^n$ is
nonempty. -/
theorem nonempty_V_one_freeGroup_fin_two {n : ℕ} (S : Set (GX Unit (Fin n))) :
    (V (1 : Unit →* FreeGroup (Fin 2)) S).Nonempty :=
  ⟨1, one_mem_V_one_freeGroup_fin_two S⟩

/-- Every coordinate group `CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S` in $n$ variables is
residually free. -/
theorem isResiduallyFree_coordGroup_one_freeGroup_fin_two {n : ℕ} (S : Set (GX Unit (Fin n))) :
    IsResiduallyFree (CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S) :=
  (isFullyResiduallyFree_of_isFreeGroup (G := FreeGroup (Fin 2))).isResiduallyFree.of_isSeparatedBy
    (CoordGroup.isSeparatedBy_coeff S)

/-- For every $n \in \mathbb{N}$ and every subset `S : Set (GX Unit (Fin n))`, the coordinate group
`CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S` is a limit group if and only if its solution locus
`V (1 : Unit →* FreeGroup (Fin 2)) S` is Zariski-irreducible in `Fin n → FreeGroup (Fin 2)`. -/
theorem isLimitGroup_coordGroup_one_iff_isIrreducible {n : ℕ} (S : Set (GX Unit (Fin n))) :
    IsLimitGroup (CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S) ↔
      @IsIrreducible (Fin n → FreeGroup (Fin 2))
        (zariskiTopology (1 : Unit →* FreeGroup (Fin 2)) (Fin n))
        (V (1 : Unit →* FreeGroup (Fin 2)) S) := by
  let ι₀ : Unit →* FreeGroup (Fin 2) := 1
  rw [isLimitGroup_iff_isFullyResiduallyFree, isIrreducible_V_iff_isDiscriminatedBy]
  refine ⟨fun ⟨_, hFRF⟩ ↦ ?_, fun hdisc ↦ ⟨inferInstance, ?_⟩⟩
  · have hdisc1 : IsDiscriminatedBy (1 : Unit →* CoordGroup ι₀ S) ι₀ :=
      isFullyResiduallyFree_iff_isDiscriminatedBy.1 hFRF
    have hcoeff : CoordGroup.coeff ι₀ S = 1 :=
      MonoidHom.ext fun _ ↦ by
        rw [CoordGroup.coeff_apply, MonoidHom.one_apply, QuotientGroup.eq_one_iff]
        exact mem_Rad.2 fun _ _ ↦ eval_inl _ _ _
    rwa [hcoeff]
  · exact (isFullyResiduallyFree_of_isFreeGroup
      (G := FreeGroup (Fin 2))).of_isDiscriminatedBy hdisc

/-- A group $G$ is finitely generated and residually free if and only if there exist $n \in
\mathbb{N}$ and a finite system `S : Finset (GX Unit (Fin n))` such that $G$ is isomorphic to
`CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S`. -/
theorem fg_and_isResiduallyFree_iff_exists_finset_coordGroup {G : Type u} [Group G] :
    Group.FG G ∧ IsResiduallyFree G ↔
      ∃ (n : ℕ) (S : Finset (GX Unit (Fin n))),
        Nonempty (G ≃* CoordGroup (1 : Unit →* FreeGroup (Fin 2)) (S : Set (GX Unit (Fin n)))) := by
  classical
  let ι₀ : Unit →* FreeGroup (Fin 2) := 1
  constructor
  · rintro ⟨hFG, hRF⟩
    obtain ⟨n, s, hs⟩ := Group.fg_iff_exists_fin_generating_family.1 hFG
    let π₀ : FreeGroup (Fin n) →* G := FreeGroup.lift s
    have hπ₀ : Function.Surjective π₀ := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs
    let π : GHom (inl : Unit →* GX Unit (Fin n)) (1 : Unit →* G) :=
      { toMonoidHom := π₀.comp (GroupAlgGeom.GX.unitEquivFreeGroup (Fin n)).toMonoidHom
        map_coeff' := fun _ ↦ by simp }
    have hπ : Function.Surjective π :=
      hπ₀.comp (GroupAlgGeom.GX.unitEquivFreeGroup (Fin n)).surjective
    have hsep : IsSeparatedBy (1 : Unit →* G) ι₀ := isResiduallyFree_iff_isSeparatedBy.1 hRF
    have hker : Rad ι₀ ((π : GX Unit (Fin n) →* G).ker : Set (GX Unit (Fin n))) =
        (π : GX Unit (Fin n) →* G).ker :=
      (isSeparatedBy_iff_Rad_ker_eq π hπ).1 hsep
    obtain ⟨S₀, -, hfin, hRad⟩ :=
      (isEquationallyNoetherian_freeGroup ι₀).exists_finite_Rad_eq
        ((π : GX Unit (Fin n) →* G).ker : Set (GX Unit (Fin n)))
    let S : Finset (GX Unit (Fin n)) := hfin.toFinset
    have hSRad : Rad ι₀ (S : Set (GX Unit (Fin n))) = (π : GX Unit (Fin n) →* G).ker := by
      simpa [S] using hRad.trans hker
    exact ⟨n, S, ⟨(QuotientGroup.liftEquiv _ hπ hSRad).symm⟩⟩
  · rintro ⟨n, S, ⟨e⟩⟩
    exact ⟨(isMulFG_congr e).2 inferInstance,
      (isResiduallyFree_coordGroup_one_freeGroup_fin_two
        (S : Set (GX Unit (Fin n)))).of_injective (f := e.toMonoidHom) e.injective⟩

/-- A group $G$ is a limit group if and only if there exist $n \in \mathbb{N}$ and a finite system
`S : Finset (GX Unit (Fin n))` such that `V (1 : Unit →* FreeGroup (Fin 2)) S` is
Zariski-irreducible and $G$ is isomorphic to `CoordGroup (1 : Unit →* FreeGroup (Fin 2)) S`. -/
theorem isLimitGroup_iff_exists_finset_irreducible_coordGroup {G : Type u} [Group G] :
    IsLimitGroup G ↔
      ∃ (n : ℕ) (S : Finset (GX Unit (Fin n))),
        @IsIrreducible (Fin n → FreeGroup (Fin 2))
          (zariskiTopology (1 : Unit →* FreeGroup (Fin 2)) (Fin n))
          (V (1 : Unit →* FreeGroup (Fin 2)) (S : Set (GX Unit (Fin n)))) ∧
        Nonempty (G ≃* CoordGroup (1 : Unit →* FreeGroup (Fin 2)) (S : Set (GX Unit (Fin n)))) := by
  constructor
  · intro hG
    obtain ⟨n, S, ⟨e⟩⟩ := fg_and_isResiduallyFree_iff_exists_finset_coordGroup.1
      ⟨hG.fg, hG.isFullyResiduallyFree.isResiduallyFree⟩
    have hCoord : IsLimitGroup
        (CoordGroup (1 : Unit →* FreeGroup (Fin 2)) (S : Set (GX Unit (Fin n)))) :=
      hG.of_mulEquiv e
    exact ⟨n, S, (isLimitGroup_coordGroup_one_iff_isIrreducible _).1 hCoord, ⟨e⟩⟩
  · rintro ⟨n, S, hirr, ⟨e⟩⟩
    exact ((isLimitGroup_coordGroup_one_iff_isIrreducible _).2 hirr).of_mulEquiv e.symm

end CoordinateCharacterization

/-! ### 4. Makanin–Razborov / BMR Finite Limit-Quotient Factorization -/

section MakaninRazborov

/-- Irredundant radical-ideal and locus decomposition over an equationally Noetherian group,
refining `IsEquationallyNoetherian.exists_discriminated_iInf_eq_Rad` with the irreducible-component
covering equality $V_\iota(S) = \bigcup_{i=1}^m V_\iota(Q_i)$. -/
private theorem exists_discriminated_iInf_eq_Rad_and_V_eq_iUnion
    {G₀ H₀ X₀ : Type*} [Group G₀] [Group H₀] {ι₀ : G₀ →* H₀}
    (h : IsEquationallyNoetherian ι₀) [Finite X₀] (S : Set (GX G₀ X₀)) :
    ∃ (m : ℕ) (Q : Fin m → RadicalIdeal ι₀ X₀),
      (∀ i, IsDiscriminatedBy (GX.quotientCoeff (Q i : Subgroup (GX G₀ X₀))) ι₀) ∧
      (∀ i j, Q i ≤ Q j → i = j) ∧
      Rad ι₀ S = (⨅ i : Fin m, (Q i : Subgroup (GX G₀ X₀))) ∧
      V ι₀ S = ⋃ i : Fin m, V ι₀ ((Q i : Subgroup (GX G₀ X₀)) : Set (GX G₀ X₀)) := by
  obtain ⟨m, T, -, hirr, hincomp, hU, -⟩ := h.exists_injective_coordGroup_toPi S
  let Q : Fin m → RadicalIdeal ι₀ X₀ := fun i ↦ RadicalIdeal.ofSet ι₀ (T i)
  refine ⟨m, Q, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, ?_⟩
  · have hdisc := isIrreducible_V_iff_isDiscriminatedBy.1 (hirr i)
    rwa [CoordGroup.coeff_def] at hdisc
  · have hV : V ι₀ (T j) ⊆ V ι₀ (T i) := by
      simpa only [Q, RadicalIdeal.coe_ofSet, V_Rad] using V_antitone ι₀ hij
    exact (hincomp j i hV).symm
  · rw [Rad_def, hU, I_iUnion]
    exact iInf_congr fun i ↦ (Rad_def (T i)).symm
  · rw [hU]
    exact Set.iUnion_congr fun i ↦ (V_Rad (T i)).symm

/-- **Makanin–Razborov / BMR finite limit-quotient factorization**: for any finitely generated group
$G$, there exist $m \ge 1$ and pairwise incomparable normal subgroups
$P_1, \dots, P_m \trianglelefteq G$ such that:
1. each quotient $G / P_i$ is a limit group;
2. $\bigcap_{i=1}^m P_i = \mathrm{freeResidual}(G)$; and
3. for every fully residually free group $H$ (in any universe) and every homomorphism
   $\varphi : G \to^* H$, there exists $i \in \{1, \dots, m\}$ with $P_i \le \ker(\varphi)$ and a
   unique homomorphism $\overline{\varphi} : G / P_i \to^* H$ satisfying
   $\overline{\varphi} \circ q_i = \varphi$. -/
theorem exists_limitGroup_quotients_factorization (G : Type u) [Group G] [Group.FG G] :
    ∃ (m : ℕ) (_ : 0 < m) (P : Fin m → Subgroup G) (_ : ∀ i, (P i).Normal),
      (∀ i j, P i ≤ P j → i = j) ∧
      (∀ i, IsLimitGroup (G ⧸ P i)) ∧
      (⨅ i : Fin m, P i) = freeResidual G ∧
      (∀ {H : Type v} [Group H], IsFullyResiduallyFree H →
        ∀ φ : G →* H, ∃ i : Fin m, P i ≤ φ.ker ∧
          ∃! φBar : G ⧸ P i →* H, φBar.comp (QuotientGroup.mk' (P i)) = φ) := by
  classical
  let ι₀ : Unit →* FreeGroup (Fin 2) := 1
  obtain ⟨n, s, hs⟩ := Group.fg_iff_exists_fin_generating_family.1 ‹Group.FG G›
  let π₀ : FreeGroup (Fin n) →* G := FreeGroup.lift s
  have hπ₀ : Function.Surjective π₀ := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs
  let π : GX Unit (Fin n) →* G :=
    π₀.comp (GroupAlgGeom.GX.unitEquivFreeGroup (Fin n)).toMonoidHom
  have hπ : Function.Surjective π :=
    hπ₀.comp (GroupAlgGeom.GX.unitEquivFreeGroup (Fin n)).surjective
  let K : Subgroup (GX Unit (Fin n)) := π.ker
  obtain ⟨m, Q, hdisc, hincomp, hRad, hU⟩ :=
    exists_discriminated_iInf_eq_Rad_and_V_eq_iUnion
      (isEquationallyNoetherian_freeGroup ι₀) (K : Set (GX Unit (Fin n)))
  have hVK1 : (1 : Fin n → FreeGroup (Fin 2)) ∈ V ι₀ (K : Set (GX Unit (Fin n))) :=
    one_mem_V_one_freeGroup_fin_two (K : Set (GX Unit (Fin n)))
  have hm : 0 < m := by
    refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
    subst hm0
    rw [hU] at hVK1
    simp at hVK1
  have hKQ (i : Fin m) : K ≤ (Q i : Subgroup (GX Unit (Fin n))) := by
    have hKRad : K ≤ Rad ι₀ (K : Set (GX Unit (Fin n))) := subset_Rad (K : Set (GX Unit (Fin n)))
    exact hKRad.trans (hRad ▸ iInf_le (fun j ↦ (Q j : Subgroup (GX Unit (Fin n)))) i)
  let P : Fin m → Subgroup G := fun i ↦ (Q i : Subgroup (GX Unit (Fin n))).map π
  have hPnorm (i : Fin m) : (P i).Normal :=
    Subgroup.Normal.map (inferInstance : (Q i : Subgroup (GX Unit (Fin n))).Normal) π hπ
  have hcomapP (i : Fin m) : (P i).comap π = (Q i : Subgroup (GX Unit (Fin n))) := by
    rw [Subgroup.comap_map_eq, sup_eq_left.2 (hKQ i)]
  refine ⟨m, hm, P, hPnorm, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hQij : Q i ≤ Q j := by
      change (Q i : Subgroup (GX Unit (Fin n))) ≤ Q j
      rw [← hcomapP i, ← hcomapP j]
      exact Subgroup.comap_mono hij
    exact hincomp i j hQij
  · intro i
    have := hPnorm i
    have hq_surj : Function.Surjective ((QuotientGroup.mk' (P i)).comp π) :=
      (QuotientGroup.mk'_surjective (P i)).comp hπ
    have hq_ker : (Q i : Subgroup (GX Unit (Fin n))) = ((QuotientGroup.mk' (P i)).comp π).ker := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', hcomapP i]
    let e : GX Unit (Fin n) ⧸ (Q i : Subgroup (GX Unit (Fin n))) ≃* G ⧸ P i :=
      QuotientGroup.liftEquiv (Q i : Subgroup (GX Unit (Fin n))) hq_surj hq_ker
    have hFRF_Qi : IsFullyResiduallyFree (GX Unit (Fin n) ⧸ (Q i : Subgroup (GX Unit (Fin n)))) :=
      (isFullyResiduallyFree_of_isFreeGroup (G := FreeGroup (Fin 2))).of_isDiscriminatedBy (hdisc i)
    exact hFRF_Qi.isLimitGroup.of_mulEquiv e
  · ext g
    obtain ⟨w, rfl⟩ := hπ g
    have hmem_inf : π w ∈ (⨅ i : Fin m, P i) ↔
        w ∈ ⨅ i : Fin m, (Q i : Subgroup (GX Unit (Fin n))) := by
      simp only [Subgroup.mem_iInf]
      exact forall_congr' fun i ↦ by rw [← Subgroup.mem_comap, hcomapP i]
    rw [hmem_inf, ← hRad, mem_freeResidual_iff, mem_Rad]
    constructor
    · intro hw φ
      let v : Fin n → FreeGroup (Fin 2) := fun j ↦ φ (s j)
      have heval_eq : eval ι₀ v = φ.comp π := by
        refine hom_ext (MonoidHom.ext fun _ ↦ by simp [ι₀, π, π₀])
          (FreeGroup.ext_hom _ _ fun j ↦ ?_)
        simp [v, π, π₀]
      have hvK : v ∈ V ι₀ (K : Set (GX Unit (Fin n))) := by
        refine mem_V.2 fun u hu ↦ ?_
        rw [heval_eq, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hu, map_one]
      simpa [heval_eq] using hw v hvK
    · intro hw v hv
      have hK_le : K ≤ (eval ι₀ v).ker := fun u hu ↦ mem_V.1 hv u hu
      let ψ₀ : GX Unit (Fin n) ⧸ K →* FreeGroup (Fin 2) :=
        QuotientGroup.lift K (eval ι₀ v) hK_le
      let eK : GX Unit (Fin n) ⧸ K ≃* G := QuotientGroup.liftEquiv K hπ rfl
      let φ : G →* FreeGroup (Fin 2) := ψ₀.comp eK.symm.toMonoidHom
      have hφπ : φ (π w) = eval ι₀ v w := by
        have heK : eK.symm (π w) = (w : GX Unit (Fin n) ⧸ K) := eK.symm_apply_eq.2 rfl
        simp [φ, ψ₀, heK]
      exact hφπ ▸ hw φ
  · intro H _ hH φ
    have := hPnorm
    suffices hex : ∃ i : Fin m, P i ≤ φ.ker by
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, hi, QuotientGroup.lift (P i) φ hi, MonoidHom.ext fun _ ↦ rfl, fun ψ hψ ↦ ?_⟩
      refine MonoidHom.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact DFunLike.congr_fun hψ x
    by_contra! hnot
    choose g hgP hgφ using fun i : Fin m ↦ Set.not_subset.1 (hnot i)
    have hg_ne (i : Fin m) : φ (g i) ≠ 1 := fun h1 ↦ hgφ i (MonoidHom.mem_ker.2 h1)
    obtain ⟨ψ, hψ⟩ := isFullyResiduallyFree_iff_fin_two.1 hH
      (Finset.univ.image fun i : Fin m ↦ φ (g i))
      (by simpa only [Finset.forall_mem_image, Finset.mem_univ, true_implies] using hg_ne)
    let θ : GX Unit (Fin n) →* FreeGroup (Fin 2) := (ψ.comp φ).comp π
    let v : Fin n → FreeGroup (Fin 2) := fun j ↦ θ (inr (FreeGroup.of j))
    have heval : eval ι₀ v = θ :=
      eval_eq_of_comp_inl (MonoidHom.ext fun _ ↦ by simp [θ, π, ι₀])
    have hvK : v ∈ V ι₀ (K : Set (GX Unit (Fin n))) := by
      refine mem_V.2 fun u hu ↦ ?_
      rw [heval]
      simp [θ, MonoidHom.mem_ker.1 hu]
    rw [hU, Set.mem_iUnion] at hvK
    obtain ⟨i₀, hvi₀⟩ := hvK
    obtain ⟨w₀, hw₀Q, hw₀g⟩ := Subgroup.mem_map.1 (hgP i₀)
    have heval_w₀ : eval ι₀ v w₀ = 1 :=
      (mem_Rad.1 ((Q i₀).isRadicalIdeal.Rad_eq.symm ▸ hw₀Q)) v hvi₀
    rw [heval] at heval_w₀
    have hψg : ψ (φ (g i₀)) = 1 := by simpa [θ, hw₀g] using heval_w₀
    exact hψ (φ (g i₀)) (Finset.mem_image_of_mem _ (Finset.mem_univ i₀)) hψg

/-- An indexed product of residually free groups is residually free. -/
theorem IsResiduallyFree.pi {κ : Type*} {L : κ → Type*} [∀ i, Group (L i)]
    (hL : ∀ i, IsResiduallyFree (L i)) :
    IsResiduallyFree ((i : κ) → L i) := by
  rw [isResiduallyFree_iff_fin_two]
  intro x hx
  have hx' : ∃ i, x i ≠ 1 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hx'
  obtain ⟨φ, hφ⟩ := isResiduallyFree_iff_fin_two.1 (hL i) (x i) hi
  exact ⟨φ.comp (Pi.evalMonoidHom L i), hφ⟩

/-- A finitely generated group $G$ (`G : Type u`) is residually free if and only if $G$ embeds into
a finite direct product of limit groups in `Type u`. -/
theorem isResiduallyFree_iff_exists_injective_pi_limitGroup {G : Type u} [Group G] [Group.FG G] :
    IsResiduallyFree G ↔
      ∃ (m : ℕ) (L : Fin m → Type u) (_ : ∀ i, Group (L i)),
        (∀ i, IsLimitGroup (L i)) ∧
        ∃ ψ : G →* ((i : Fin m) → L i), Function.Injective ψ := by
  constructor
  · intro hG
    obtain ⟨m, -, P, hPnorm, -, hLim, hInf, -⟩ :=
      exists_limitGroup_quotients_factorization.{u, u} G
    refine ⟨m, fun i ↦ G ⧸ P i, fun i ↦ inferInstance, hLim,
      MonoidHom.pi fun i ↦ QuotientGroup.mk' (P i), ?_⟩
    rw [injective_iff_map_eq_one]
    intro g hg
    have hg_inf : g ∈ ⨅ i : Fin m, P i := by
      rw [Subgroup.mem_iInf]
      intro i
      exact (QuotientGroup.eq_one_iff g).1 (congr_fun hg i)
    rw [hInf, freeResidual_eq_bot_iff.2 hG, Subgroup.mem_bot] at hg_inf
    exact hg_inf
  · rintro ⟨m, L, _, hLim, ψ, hψ⟩
    exact (IsResiduallyFree.pi fun i ↦
      (hLim i).isFullyResiduallyFree.isResiduallyFree).of_injective hψ

/-- **Sharpness of full residual freeness in Makanin–Razborov factorization**: for the finitely
generated residually free group $G = F_2 \times \mathbb{Z}$, the identity homomorphism
`MonoidHom.id G` does not factor through any limit group $L$ (in any universe). -/
theorem not_exists_limitGroup_factorization_id_freeGroup_prod_int :
    ¬ ∃ (L : Type v) (_ : Group L),
        IsLimitGroup L ∧
        ∃ (q : FreeGroup (Fin 2) × Multiplicative ℤ →* L)
          (fBar : L →* FreeGroup (Fin 2) × Multiplicative ℤ),
          fBar.comp q = MonoidHom.id (FreeGroup (Fin 2) × Multiplicative ℤ) := by
  rintro ⟨L, _, hL, q, fBar, hcomp⟩
  have hq_inj : Function.Injective q :=
    Function.LeftInverse.injective (g := fBar) fun x ↦ DFunLike.congr_fun hcomp x
  exact not_isLimitGroup_freeGroup_prod_int (hL.of_injective hq_inj)

end MakaninRazborov

end LimitGroup
