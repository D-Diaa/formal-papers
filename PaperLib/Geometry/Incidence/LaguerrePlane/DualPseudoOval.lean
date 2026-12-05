module

public import PaperLib.Geometry.Incidence.LaguerrePlane.ElationDerivedAffine

import Mathlib.FieldTheory.Finiteness

/-!
# Dual Pseudo-Ovals and Perspectivity Groups of Laguerre Planes

This module formalizes dual pseudo-oval Laguerre plane incidence structures
$\mathcal{L}(\overline{\mathcal{O}})$, the semidirect-product group of perspectivities
$E(F, V) = V \rtimes F^\times$ acting by kernel automorphisms on
$\mathcal{L}(\overline{\mathcal{O}})$, functoriality under field and linear equivalences, the
Casse–Thas–Wild and Steinke characterization of finite dual pseudo-ovals
$\overline{\mathcal{O}} \subseteq \mathrm{Sub}_F(V)$, and the concrete order-$2$ dual pseudo-oval
realization over $\mathbb{Z}/2\mathbb{Z}$ together with non-tautology counterexamples.

## Main declarations

* `LaguerrePlane.DualPseudoOvalPoint`, `LaguerrePlane.dualPseudoOvalLineSet`,
  `LaguerrePlane.dualPseudoOvalCircleSet`, `LaguerrePlane.dualPseudoOvalLaguerrePlane`: dual
  pseudo-oval point carrier, line/circle incidence sets, and $\mathcal{L}(\overline{\mathcal{O}})$.
* `LaguerrePlane.Perspectivity`, `LaguerrePlane.Perspectivity.equivProd`,
  `LaguerrePlane.Perspectivity.scaleHom`, `LaguerrePlane.translationToPerspectivity`,
  `LaguerrePlane.scaleToPerspectivity`, `LaguerrePlane.perspectivityAut`,
  `LaguerrePlane.perspectivityKernelHom`, `LaguerrePlane.perspectivityKernelHom_injective`,
  `LaguerrePlane.isElationLaguerrePlane_dualPseudoOvalLaguerrePlane`,
  `LaguerrePlane.Perspectivity.mapRingEquiv`: perspectivity group $V \rtimes F^\times$, kernel
  embedding, elation circle transitivity, and field functoriality.
* `LaguerrePlane.IsDualPseudoOval`, `LaguerrePlane.IsDualPseudoOval.finrank_inf_eq`,
  `LaguerrePlane.IsDualPseudoOval.sup_eq_top`,
  `LaguerrePlane.IsDualPseudoOval.isLaguerrePlane_dualPseudoOvalLaguerrePlane`,
  `LaguerrePlane.IsDualPseudoOval.dualPseudoOvalLaguerrePlane_hasOrder`,
  `LaguerrePlane.isDualPseudoOval_of_isLaguerrePlane`,
  `LaguerrePlane.isDualPseudoOval_iff_isLaguerrePlane_and_hasOrder`,
  `LaguerrePlane.dualPseudoOvalLinearIso`, `LaguerrePlane.isDualPseudoOval_image_map_iff`: the
  `IsDualPseudoOval` mixin class, intersection/span formulas, Laguerre plane characterization, and
  invariance under linear equivalences.
* `LaguerrePlane.orderTwoDualPseudoOval`, `LaguerrePlane.orderTwoDualPseudoOvalIso`,
  `LaguerrePlane.isIso_orderTwoDualPseudoOvalIso`, `LaguerrePlane.instIsDualPseudoOvalOrderTwo`,
  `LaguerrePlane.not_isDualPseudoOval_two_orderTwoDualPseudoOval`,
  `LaguerrePlane.not_isDualPseudoOval_axialPencilSubspaces`: order-$2$ dual pseudo-oval realization
  over $\mathbb{Z}/2\mathbb{Z}$ and non-tautology witnesses.
-/

@[expose] public section

section PerspectivityCarrier
namespace LaguerrePlane
variable {F V : Type*} [Field F]

variable (F V) in
/-- A perspectivity of $(F, V)$ with axis at infinity, acting on $V$ as $c \mapsto u + a \cdot c$
for $u \in V$ and $a \in F^\times$. -/
@[ext] structure Perspectivity where
  /-- The translation vector in $V$ (elation part). -/
  trans : V
  /-- The nonzero scalar factor in $F^\times$ (homology part). -/
  scale : Fˣ

@[simp] lemma Perspectivity.mk_trans (u : V) (a : Fˣ) : (Perspectivity.mk u a).trans = u := rfl

@[simp] lemma Perspectivity.mk_scale (u : V) (a : Fˣ) : (Perspectivity.mk u a).scale = a := rfl

variable (F V) in
/-- Canonical equivalence between `LaguerrePlane.Perspectivity` and $V \times F^\times$. -/
def Perspectivity.equivProd : Perspectivity F V ≃ V × Fˣ :=
  ⟨fun g ↦ (g.trans, g.scale), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (F V) in
lemma Perspectivity.equivProd_def : Perspectivity.equivProd F V =
    ⟨fun g ↦ (g.trans, g.scale), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma Perspectivity.equivProd_apply (g : Perspectivity F V) :
    Perspectivity.equivProd F V g = (g.trans, g.scale) := rfl

@[simp, grind =] lemma Perspectivity.equivProd_symm_apply (p : V × Fˣ) :
    (Perspectivity.equivProd F V).symm p = ⟨p.1, p.2⟩ := rfl
end LaguerrePlane
end PerspectivityCarrier

section PerspectivityOne
namespace LaguerrePlane
variable {F V : Type*} [Field F] [AddCommGroup V]

namespace Perspectivity
/-- Identity perspectivity $(0, 1)$ in `LaguerrePlane.Perspectivity`. -/
instance instOne : One (Perspectivity F V) := ⟨⟨0, 1⟩⟩

@[simp, grind =] lemma one_trans : (1 : Perspectivity F V).trans = 0 := rfl

@[simp, grind =] lemma one_scale : (1 : Perspectivity F V).scale = 1 := rfl
end Perspectivity
end LaguerrePlane
end PerspectivityOne

section DualPseudoOvalIncidence
namespace LaguerrePlane
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Point carrier $\bigsqcup_{H \in \overline{\mathcal{O}}} (V / H)$ of
$\mathcal{L}(\overline{\mathcal{O}})$. -/
abbrev DualPseudoOvalPoint (Obar : Set (Submodule F V)) : Type _ := Σ H : Obar, V ⧸ H.1

/-- Line incidence set in $\mathcal{L}(\overline{\mathcal{O}})$ at subspace $H$. -/
def dualPseudoOvalLineSet {Obar : Set (Submodule F V)} (H : Obar) :
    Set (DualPseudoOvalPoint Obar) := { p | p.1 = H }

lemma dualPseudoOvalLineSet_def {Obar : Set (Submodule F V)} (H : Obar) :
    dualPseudoOvalLineSet H = { p : DualPseudoOvalPoint Obar | p.1 = H } := rfl

@[simp, grind =] lemma mem_dualPseudoOvalLineSet_iff {Obar : Set (Submodule F V)} {H : Obar}
    {p : DualPseudoOvalPoint Obar} : p ∈ dualPseudoOvalLineSet H ↔ p.1 = H := Iff.rfl

/-- Circle incidence set in $\mathcal{L}(\overline{\mathcal{O}})$ for circle $c \in V$. -/
def dualPseudoOvalCircleSet {Obar : Set (Submodule F V)} (c : V) :
    Set (DualPseudoOvalPoint Obar) := { p | p.1.1.mkQ c = p.2 }

lemma dualPseudoOvalCircleSet_def {Obar : Set (Submodule F V)} (c : V) :
    dualPseudoOvalCircleSet (Obar := Obar) c =
      { p : DualPseudoOvalPoint Obar | p.1.1.mkQ c = p.2 } := rfl

@[simp, grind =] lemma mem_dualPseudoOvalCircleSet_iff {Obar : Set (Submodule F V)} {c : V}
    {p : DualPseudoOvalPoint Obar} : p ∈ dualPseudoOvalCircleSet c ↔ p.1.1.mkQ c = p.2 := Iff.rfl

/-- The dual pseudo-oval Laguerre plane incidence structure $\mathcal{L}(\overline{\mathcal{O}})$
associated to a family `Obar` of subspaces of $V$. -/
def dualPseudoOvalLaguerrePlane (Obar : Set (Submodule F V)) :
    LaguerrePlane (DualPseudoOvalPoint Obar) Obar V :=
  ⟨dualPseudoOvalLineSet, dualPseudoOvalCircleSet⟩

lemma dualPseudoOvalLaguerrePlane_def (Obar : Set (Submodule F V)) :
    dualPseudoOvalLaguerrePlane Obar = ⟨dualPseudoOvalLineSet, dualPseudoOvalCircleSet⟩ := rfl

@[simp, grind =] lemma dualPseudoOvalLaguerrePlane_lineSet (Obar : Set (Submodule F V)) (H : Obar) :
    (dualPseudoOvalLaguerrePlane Obar).lineSet H = dualPseudoOvalLineSet H := rfl

@[simp, grind =] lemma dualPseudoOvalLaguerrePlane_circleSet (Obar : Set (Submodule F V)) (c : V) :
    (dualPseudoOvalLaguerrePlane Obar).circleSet c = dualPseudoOvalCircleSet c := rfl

namespace Perspectivity
/-- Composition of perspectivities in `LaguerrePlane.Perspectivity`. -/
instance instMul : Mul (Perspectivity F V) where
  mul g h := ⟨g.trans + (g.scale : F) • h.trans, g.scale * h.scale⟩

/-- Inverse of a perspectivity in `LaguerrePlane.Perspectivity`. -/
instance instInv : Inv (Perspectivity F V) where
  inv g := ⟨-((g.scale⁻¹ : Fˣ) : F) • g.trans, g.scale⁻¹⟩

@[simp, grind =] lemma mul_trans (g h : Perspectivity F V) :
    (g * h).trans = g.trans + (g.scale : F) • h.trans := rfl

@[simp, grind =] lemma mul_scale (g h : Perspectivity F V) :
    (g * h).scale = g.scale * h.scale := rfl

@[simp, grind =] lemma inv_trans (g : Perspectivity F V) :
    g⁻¹.trans = -((g.scale⁻¹ : Fˣ) : F) • g.trans := rfl

@[simp, grind =] lemma inv_scale (g : Perspectivity F V) :
    g⁻¹.scale = g.scale⁻¹ := rfl

/-- Semidirect-product group structure on `LaguerrePlane.Perspectivity`. -/
instance instGroup : Group (Perspectivity F V) where
  mul_assoc g h k := by ext : 1 <;> simp [smul_add, smul_smul, add_assoc, mul_assoc]
  one_mul g := by ext : 1 <;> simp
  mul_one g := by ext : 1 <;> simp
  inv_mul_cancel g := by ext : 1 <;> simp
end Perspectivity

variable (F V) in
/-- Scaling projection homomorphism mapping each `Perspectivity` to its scalar factor. -/
def Perspectivity.scaleHom : Perspectivity F V →* Fˣ := ⟨⟨fun g ↦ g.scale, rfl⟩, fun _ _ ↦ rfl⟩

variable (F V) in
lemma Perspectivity.scaleHom_def :
    Perspectivity.scaleHom F V = ⟨⟨fun g ↦ g.scale, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma Perspectivity.scaleHom_apply (g : Perspectivity F V) :
    Perspectivity.scaleHom F V g = g.scale := rfl

variable (F V) in
/-- Translation group embedding mapping $v \in V$ to $(v, 1)$ in `LaguerrePlane.Perspectivity`. -/
def translationToPerspectivity : Multiplicative V →* Perspectivity F V :=
  ⟨⟨fun v ↦ ⟨Multiplicative.toAdd v, 1⟩, rfl⟩, fun _ _ ↦ by ext : 1 <;> simp⟩

variable (F V) in
lemma translationToPerspectivity_def :
    (translationToPerspectivity F V : Multiplicative V → Perspectivity F V) =
      fun v ↦ ⟨Multiplicative.toAdd v, 1⟩ := rfl

@[simp, grind =] lemma translationToPerspectivity_apply (v : Multiplicative V) :
    translationToPerspectivity F V v = ⟨Multiplicative.toAdd v, 1⟩ := rfl

variable (F V) in
/-- The translation homomorphism `LaguerrePlane.translationToPerspectivity` is injective. -/
theorem translationToPerspectivity_injective :
    Function.Injective (translationToPerspectivity F V) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (congrArg Perspectivity.trans h)

variable (F V) in
/-- Homothety (scaling) group embedding mapping $a \in F^\times$ to $(0, a)$ in `Perspectivity`. -/
def scaleToPerspectivity : Fˣ →* Perspectivity F V :=
  ⟨⟨fun a ↦ ⟨0, a⟩, rfl⟩, fun _ _ ↦ by ext : 1 <;> simp⟩

variable (F V) in
lemma scaleToPerspectivity_def :
    (scaleToPerspectivity F V : Fˣ → Perspectivity F V) = fun a ↦ ⟨0, a⟩ := rfl

@[simp, grind =] lemma scaleToPerspectivity_apply (a : Fˣ) :
    scaleToPerspectivity F V a = ⟨0, a⟩ := rfl

variable (F V) in
/-- The scaling homomorphism `LaguerrePlane.scaleToPerspectivity` is injective. -/
theorem scaleToPerspectivity_injective : Function.Injective (scaleToPerspectivity F V) :=
  fun _ _ h ↦ congrArg Perspectivity.scale h

/-- Permutation action of `LaguerrePlane.Perspectivity` on `LaguerrePlane.DualPseudoOvalPoint`. -/
def perspectivityPointEquiv {Obar : Set (Submodule F V)} (g : Perspectivity F V) :
    DualPseudoOvalPoint Obar ≃ DualPseudoOvalPoint Obar where
  toFun p := ⟨p.1, p.1.1.mkQ g.trans + (g.scale : F) • p.2⟩
  invFun p := ⟨p.1, p.1.1.mkQ g⁻¹.trans + (g⁻¹.scale : F) • p.2⟩
  left_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl <| heq_of_eq <| by dsimp only; simp [smul_add, smul_smul]
  right_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl <| heq_of_eq <| by dsimp only; simp [smul_add, smul_smul]

lemma perspectivityPointEquiv_def {Obar : Set (Submodule F V)} (g : Perspectivity F V) :
    (perspectivityPointEquiv (Obar := Obar) g :
      DualPseudoOvalPoint Obar → DualPseudoOvalPoint Obar) =
        fun p ↦ ⟨p.1, p.1.1.mkQ g.trans + (g.scale : F) • p.2⟩ := rfl

@[simp, grind =] lemma perspectivityPointEquiv_apply {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) (p : DualPseudoOvalPoint Obar) :
    perspectivityPointEquiv g p = ⟨p.1, p.1.1.mkQ g.trans + (g.scale : F) • p.2⟩ := rfl

@[simp, grind =] lemma perspectivityPointEquiv_symm_apply {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) (p : DualPseudoOvalPoint Obar) :
    (perspectivityPointEquiv g).symm p = perspectivityPointEquiv g⁻¹ p := rfl

/-- Permutation action of `LaguerrePlane.Perspectivity` on circles $V$. -/
def perspectivityCircleEquiv (g : Perspectivity F V) : V ≃ V where
  toFun c := g.trans + (g.scale : F) • c
  invFun c := g⁻¹.trans + (g⁻¹.scale : F) • c
  left_inv c := by dsimp only; simp [smul_add, smul_smul]
  right_inv c := by dsimp only; simp [smul_add, smul_smul]

lemma perspectivityCircleEquiv_def (g : Perspectivity F V) :
    (perspectivityCircleEquiv g : V → V) = fun c ↦ g.trans + (g.scale : F) • c := rfl

@[simp, grind =] lemma perspectivityCircleEquiv_apply (g : Perspectivity F V) (c : V) :
    perspectivityCircleEquiv g c = g.trans + (g.scale : F) • c := rfl

@[simp, grind =] lemma perspectivityCircleEquiv_symm_apply (g : Perspectivity F V) (c : V) :
    (perspectivityCircleEquiv g).symm c = perspectivityCircleEquiv g⁻¹ c := rfl

/-- Every perspectivity fixes every generator line set `LaguerrePlane.dualPseudoOvalLineSet`. -/
theorem perspectivityPointEquiv_mem_dualPseudoOvalLineSet_iff {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) (p : DualPseudoOvalPoint Obar) (H : Obar) :
    perspectivityPointEquiv g p ∈ dualPseudoOvalLineSet H ↔ p ∈ dualPseudoOvalLineSet H := Iff.rfl

/-- Perspectivities preserve and reflect dual pseudo-oval point-circle incidence. -/
theorem perspectivityPointEquiv_mem_dualPseudoOvalCircleSet_iff {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) (p : DualPseudoOvalPoint Obar) (c : V) :
    perspectivityPointEquiv g p ∈ dualPseudoOvalCircleSet (perspectivityCircleEquiv g c) ↔
      p ∈ dualPseudoOvalCircleSet c := by simp [smul_right_inj g.scale.ne_zero]

/-- Carrier automorphism of `dualPseudoOvalLaguerrePlane` induced by $g \in E(F, V)$. -/
def perspectivityAut {Obar : Set (Submodule F V)} (g : Perspectivity F V) :
    (dualPseudoOvalLaguerrePlane Obar).Aut :=
  ⟨⟨perspectivityPointEquiv g, Equiv.refl Obar, perspectivityCircleEquiv g⟩⟩

lemma perspectivityAut_def {Obar : Set (Submodule F V)} (g : Perspectivity F V) :
    perspectivityAut (Obar := Obar) g =
      ⟨⟨perspectivityPointEquiv g, Equiv.refl Obar, perspectivityCircleEquiv g⟩⟩ := rfl

@[simp, grind =] lemma perspectivityAut_pointEquiv {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) :
    (perspectivityAut (Obar := Obar) g).pointEquiv = perspectivityPointEquiv g := rfl

@[simp, grind =] lemma perspectivityAut_lineEquiv {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) :
    (perspectivityAut (Obar := Obar) g).lineEquiv = Equiv.refl Obar := rfl

@[simp, grind =] lemma perspectivityAut_circleEquiv {Obar : Set (Submodule F V)}
    (g : Perspectivity F V) :
    (perspectivityAut (Obar := Obar) g).circleEquiv = perspectivityCircleEquiv g := rfl

/-- Every `LaguerrePlane.perspectivityAut` preserves line and circle incidence. -/
theorem isIso_perspectivityAut {Obar : Set (Submodule F V)} (g : Perspectivity F V) :
    (dualPseudoOvalLaguerrePlane Obar).IsIso (dualPseudoOvalLaguerrePlane Obar)
      (perspectivityAut g).toIso :=
  ⟨fun p H ↦ perspectivityPointEquiv_mem_dualPseudoOvalLineSet_iff g p H,
   fun p c ↦ perspectivityPointEquiv_mem_dualPseudoOvalCircleSet_iff g p c⟩

/-- Every `LaguerrePlane.perspectivityAut` belongs to the kernel subgroup. -/
theorem perspectivityAut_mem_kernel {Obar : Set (Submodule F V)} (g : Perspectivity F V) :
    perspectivityAut (Obar := Obar) g ∈ (dualPseudoOvalLaguerrePlane Obar).kernel :=
  (dualPseudoOvalLaguerrePlane Obar).mem_kernel_iff.mpr ⟨isIso_perspectivityAut g, fun _ ↦ rfl⟩

/-- The identity perspectivity induces the identity automorphism of
`dualPseudoOvalLaguerrePlane`. -/
lemma perspectivityAut_one {Obar : Set (Submodule F V)} :
    perspectivityAut (Obar := Obar) 1 = ⟨Iso.refl (dualPseudoOvalLaguerrePlane Obar)⟩ :=
  Aut.ext (Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl <| heq_of_eq <| by dsimp; simp) rfl
    (Equiv.ext fun _ ↦ by simp)

/-- `LaguerrePlane.perspectivityAut` is multiplicative in `LaguerrePlane.Perspectivity`. -/
lemma perspectivityAut_mul {Obar : Set (Submodule F V)} (g h : Perspectivity F V) :
    perspectivityAut (Obar := Obar) (g * h) = perspectivityAut g * perspectivityAut h :=
  Aut.ext (Equiv.ext fun ⟨_, _⟩ ↦ Sigma.ext rfl <| heq_of_eq <| by
      dsimp; simp [smul_add, smul_smul, add_assoc])
    rfl (Equiv.ext fun _ ↦ by simp [smul_add, smul_smul, add_assoc])

/-- Group homomorphism from `Perspectivity` to `(dualPseudoOvalLaguerrePlane Obar).kernel`. -/
def perspectivityKernelHom (Obar : Set (Submodule F V)) :
    Perspectivity F V →* (dualPseudoOvalLaguerrePlane Obar).kernel where
  toFun g := ⟨perspectivityAut g, perspectivityAut_mem_kernel g⟩
  map_one' := Subtype.ext perspectivityAut_one
  map_mul' g h := Subtype.ext (perspectivityAut_mul g h)

lemma perspectivityKernelHom_def (Obar : Set (Submodule F V)) :
    (perspectivityKernelHom Obar : Perspectivity F V → (dualPseudoOvalLaguerrePlane Obar).kernel) =
      fun g ↦ ⟨perspectivityAut g, perspectivityAut_mem_kernel g⟩ := rfl

@[simp, grind =] lemma coe_perspectivityKernelHom_apply (Obar : Set (Submodule F V))
    (g : Perspectivity F V) : (perspectivityKernelHom Obar g).1 = perspectivityAut g := rfl

/-- Over any nontrivial vector space $V$, `LaguerrePlane.perspectivityKernelHom` is injective. -/
theorem perspectivityKernelHom_injective [Nontrivial V] (Obar : Set (Submodule F V)) :
    Function.Injective (perspectivityKernelHom Obar) := by
  intro g h e
  have hc (c : V) : perspectivityCircleEquiv g c = perspectivityCircleEquiv h c := by
    simpa using congrArg (fun a : (dualPseudoOvalLaguerrePlane Obar).Aut ↦ a.circleEquiv c)
      (congrArg Subtype.val e)
  have ht : g.trans = h.trans := by simpa using hc 0
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv' := hc v; simp only [perspectivityCircleEquiv_apply, ht] at hv'
  have hs : (g.scale : F) • v = (h.scale : F) • v := add_left_cancel hv'
  exact Perspectivity.ext ht (Units.ext ((smul_left_injective F hv) hs))

/-- For every family `Obar` of subspaces of $V$, `LaguerrePlane.dualPseudoOvalLaguerrePlane`
satisfies `LaguerrePlane.IsElationLaguerrePlane`. -/
theorem isElationLaguerrePlane_dualPseudoOvalLaguerrePlane (Obar : Set (Submodule F V)) :
    (dualPseudoOvalLaguerrePlane Obar).IsElationLaguerrePlane :=
  (dualPseudoOvalLaguerrePlane Obar).isElationLaguerrePlane_iff.mpr fun c₁ c₂ ↦
    ⟨perspectivityAut (translationToPerspectivity F V (Multiplicative.ofAdd (c₂ - c₁))),
      perspectivityAut_mem_kernel _, by simp⟩
end LaguerrePlane
end DualPseudoOvalIncidence

section PerspectivityFunctoriality
namespace LaguerrePlane
variable {F K : Type*} [Field F] [Field K]

/-- Group isomorphism $E(F, F^n) \simeq E(K, K^n)$ induced by $e : F \simeq+* K$. -/
def Perspectivity.mapRingEquiv (e : F ≃+* K) (n : ℕ) :
    Perspectivity F (Fin n → F) ≃* Perspectivity K (Fin n → K) where
  toFun g := ⟨fun i ↦ e (g.trans i), Units.map e.toMonoidHom g.scale⟩
  invFun g := ⟨fun i ↦ e.symm (g.trans i), Units.map e.symm.toMonoidHom g.scale⟩
  left_inv g := Perspectivity.ext (funext fun i ↦ by simp) (Units.ext (by simp))
  right_inv g := Perspectivity.ext (funext fun i ↦ by simp) (Units.ext (by simp))
  map_mul' g h := Perspectivity.ext
    (funext fun i ↦ by simp [Pi.add_apply, Pi.smul_apply]) (Units.ext (by simp))

lemma Perspectivity.mapRingEquiv_def (e : F ≃+* K) (n : ℕ) :
    (Perspectivity.mapRingEquiv e n : Perspectivity F (Fin n → F) → Perspectivity K (Fin n → K)) =
      fun g ↦ ⟨fun i ↦ e (g.trans i), Units.map e.toMonoidHom g.scale⟩ := rfl

@[simp, grind =] lemma Perspectivity.mapRingEquiv_trans (e : F ≃+* K) (n : ℕ)
    (g : Perspectivity F (Fin n → F)) (i : Fin n) :
    (Perspectivity.mapRingEquiv e n g).trans i = e (g.trans i) := rfl

@[simp, grind =] lemma Perspectivity.mapRingEquiv_scale (e : F ≃+* K) (n : ℕ)
    (g : Perspectivity F (Fin n → F)) :
    (Perspectivity.mapRingEquiv e n g).scale = Units.map e.toMonoidHom g.scale := rfl

@[simp, grind =] lemma Perspectivity.mapRingEquiv_symm (e : F ≃+* K) (n : ℕ) :
    (Perspectivity.mapRingEquiv e n).symm = Perspectivity.mapRingEquiv e.symm n := rfl
end LaguerrePlane
end PerspectivityFunctoriality

section DualPseudoOvalLinearEquiv
namespace LaguerrePlane
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Generator-line bijection induced by a linear equivalence $e : V \simeq_F W$. -/
def dualPseudoOvalMapLineEquiv (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    Obar ≃ (Submodule.map (e : V →ₗ[F] W) '' Obar : Set (Submodule F W)) :=
  (Submodule.orderIsoMapComap e).toEquiv.image Obar

lemma dualPseudoOvalMapLineEquiv_def (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    dualPseudoOvalMapLineEquiv e Obar = (Submodule.orderIsoMapComap e).toEquiv.image Obar := rfl

@[simp, grind =] lemma coe_dualPseudoOvalMapLineEquiv_apply (e : V ≃ₗ[F] W)
    (Obar : Set (Submodule F V)) (H : Obar) :
    ((dualPseudoOvalMapLineEquiv e Obar H : Submodule.map (e : V →ₗ[F] W) '' Obar) :
      Submodule F W) = Submodule.map (e : V →ₗ[F] W) H.1 := rfl

@[simp, grind =] lemma coe_dualPseudoOvalMapLineEquiv_symm_apply (e : V ≃ₗ[F] W)
    (Obar : Set (Submodule F V))
    (K : (Submodule.map (e : V →ₗ[F] W) '' Obar : Set (Submodule F W))) :
    ((dualPseudoOvalMapLineEquiv e Obar).symm K : Submodule F V) =
      Submodule.comap (e : V →ₗ[F] W) K.1 := rfl

/-- Point bijection on `DualPseudoOvalPoint` induced by $e : V \simeq_F W$. -/
def dualPseudoOvalMapPointEquiv (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    DualPseudoOvalPoint Obar ≃ DualPseudoOvalPoint (Submodule.map (e : V →ₗ[F] W) '' Obar) :=
  Equiv.sigmaCongr (dualPseudoOvalMapLineEquiv e Obar) fun H ↦
    (Submodule.Quotient.equiv H.1 (dualPseudoOvalMapLineEquiv e Obar H).1 e rfl).toEquiv

lemma dualPseudoOvalMapPointEquiv_def (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    dualPseudoOvalMapPointEquiv e Obar = Equiv.sigmaCongr (dualPseudoOvalMapLineEquiv e Obar)
      fun H ↦
        (Submodule.Quotient.equiv H.1 (dualPseudoOvalMapLineEquiv e Obar H).1 e rfl).toEquiv :=
  rfl

@[simp, grind =] lemma dualPseudoOvalMapPointEquiv_apply (e : V ≃ₗ[F] W)
    (Obar : Set (Submodule F V)) (p : DualPseudoOvalPoint Obar) :
    dualPseudoOvalMapPointEquiv e Obar p = ⟨dualPseudoOvalMapLineEquiv e Obar p.1,
      Submodule.Quotient.equiv p.1.1 (dualPseudoOvalMapLineEquiv e Obar p.1).1 e rfl p.2⟩ := rfl

/-- Canonical `LaguerrePlane.Iso` induced by a linear equivalence $e : V \simeq_F W$. -/
@[simps] def dualPseudoOvalLinearIso (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    (dualPseudoOvalLaguerrePlane Obar).Iso
      (dualPseudoOvalLaguerrePlane (Submodule.map (e : V →ₗ[F] W) '' Obar)) where
  pointEquiv := dualPseudoOvalMapPointEquiv e Obar
  lineEquiv := dualPseudoOvalMapLineEquiv e Obar
  circleEquiv := e.toEquiv

lemma dualPseudoOvalLinearIso_def (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    dualPseudoOvalLinearIso e Obar =
      ⟨dualPseudoOvalMapPointEquiv e Obar, dualPseudoOvalMapLineEquiv e Obar, e.toEquiv⟩ := rfl

/-- `LaguerrePlane.dualPseudoOvalLinearIso` is an incidence-preserving `LaguerrePlane.IsIso`. -/
theorem isIso_dualPseudoOvalLinearIso (e : V ≃ₗ[F] W) (Obar : Set (Submodule F V)) :
    (dualPseudoOvalLaguerrePlane Obar).IsIso
      (dualPseudoOvalLaguerrePlane (Submodule.map (e : V →ₗ[F] W) '' Obar))
      (dualPseudoOvalLinearIso e Obar) := by
  refine ⟨fun ⟨H, y⟩ H' ↦ by simp, fun ⟨H, y⟩ c ↦ ?_⟩
  simp only [dualPseudoOvalLaguerrePlane_circleSet, mem_dualPseudoOvalCircleSet_iff,
    dualPseudoOvalLinearIso_pointEquiv, dualPseudoOvalLinearIso_circleEquiv,
    dualPseudoOvalMapPointEquiv_apply, LinearEquiv.coe_toEquiv]
  let qEquiv := Submodule.Quotient.equiv H.1 (dualPseudoOvalMapLineEquiv e Obar H).1 e
    (coe_dualPseudoOvalMapLineEquiv_apply e Obar H).symm
  change qEquiv (H.1.mkQ c) = qEquiv y ↔ H.1.mkQ c = y
  exact qEquiv.injective.eq_iff
end LaguerrePlane
end DualPseudoOvalLinearEquiv

section DualPseudoOval
namespace LaguerrePlane

/-- A family `Obar` of subspaces of a vector space $V$ over a finite field $F$ is a **dual
pseudo-oval** of parameter $n$ if $0 < n$, $|\overline{\mathcal{O}}| = |F|^n + 1$,
$\dim_F(V) = 3n$, every $H \in \overline{\mathcal{O}}$ has dimension $2n$, and any three pairwise
distinct subspaces in $\overline{\mathcal{O}}$ have trivial triple intersection. -/
class IsDualPseudoOval (F : Type*) [Field F] [Finite F] {V : Type*} [AddCommGroup V] [Module F V]
    (n : ℕ) (Obar : Set (Submodule F V)) : Prop where
  /-- Positivity of the dual pseudo-oval parameter $n$. -/
  pos : 0 < n
  /-- Cardinality $|F|^n + 1$ of the subspace family `Obar`. -/
  card_eq : Nat.card Obar = Nat.card F ^ n + 1
  /-- Ambient vector space dimension $\dim_F(V) = 3n$. -/
  finrank_eq : Module.finrank F V = 3 * n
  /-- Subspace dimension $\dim_F(H) = 2n$ for every $H \in \overline{\mathcal{O}}$. -/
  finrank_mem : ∀ ⦃H : Submodule F V⦄, H ∈ Obar → Module.finrank F H = 2 * n
  /-- Trivial triple intersection of any three pairwise distinct subspaces in `Obar`. -/
  inf_inf_eq_bot :
    ∀ ⦃H₁ : Submodule F V⦄, H₁ ∈ Obar → ∀ ⦃H₂ : Submodule F V⦄, H₂ ∈ Obar →
      ∀ ⦃H₃ : Submodule F V⦄, H₃ ∈ Obar → H₁ ≠ H₂ → H₁ ≠ H₃ → H₂ ≠ H₃ → H₁ ⊓ H₂ ⊓ H₃ = ⊥

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Characterization of `LaguerrePlane.IsDualPseudoOval` in terms of its five defining axioms. -/
theorem isDualPseudoOval_iff {n : ℕ} {Obar : Set (Submodule F V)} :
    IsDualPseudoOval F n Obar ↔
      0 < n ∧ Nat.card Obar = Nat.card F ^ n + 1 ∧ Module.finrank F V = 3 * n ∧
        (∀ ⦃H : Submodule F V⦄, H ∈ Obar → Module.finrank F H = 2 * n) ∧
        ∀ ⦃H₁ : Submodule F V⦄, H₁ ∈ Obar → ∀ ⦃H₂ : Submodule F V⦄, H₂ ∈ Obar →
          ∀ ⦃H₃ : Submodule F V⦄, H₃ ∈ Obar → H₁ ≠ H₂ → H₁ ≠ H₃ → H₂ ≠ H₃ → H₁ ⊓ H₂ ⊓ H₃ = ⊥ :=
  ⟨fun h ↦ ⟨h.pos, h.card_eq, h.finrank_eq, h.finrank_mem, h.inf_inf_eq_bot⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Transport of `LaguerrePlane.IsDualPseudoOval` along a linear equivalence $e : V \simeq_F W$. -/
theorem IsDualPseudoOval.map_linearEquiv {W : Type*} [AddCommGroup W] [Module F W] {n : ℕ}
    {Obar : Set (Submodule F V)} (e : V ≃ₗ[F] W) [h : IsDualPseudoOval F n Obar] :
    IsDualPseudoOval F n (Submodule.map (e : V →ₗ[F] W) '' Obar) where
  pos := h.pos
  card_eq := (Nat.card_congr (dualPseudoOvalMapLineEquiv e Obar).symm).trans h.card_eq
  finrank_eq := e.symm.finrank_eq.trans h.finrank_eq
  finrank_mem := by
    rintro _ ⟨H, hH, rfl⟩; exact (e.submoduleMap H).symm.finrank_eq.trans (h.finrank_mem hH)
  inf_inf_eq_bot := by
    rintro _ ⟨H₁, h₁, rfl⟩ _ ⟨H₂, h₂, rfl⟩ _ ⟨H₃, h₃, rfl⟩ h₁₂ h₁₃ h₂₃
    let o := Submodule.orderIsoMapComap e
    change o H₁ ⊓ o H₂ ⊓ o H₃ = ⊥
    rw [← o.map_inf, ← o.map_inf, h.inf_inf_eq_bot h₁ h₂ h₃ (fun he ↦ h₁₂ (congrArg o he))
      (fun he ↦ h₁₃ (congrArg o he)) (fun he ↦ h₂₃ (congrArg o he)), o.map_bot]

/-- Linear equivalences preserve and reflect `LaguerrePlane.IsDualPseudoOval`. -/
theorem isDualPseudoOval_image_map_iff {W : Type*} [AddCommGroup W] [Module F W] {n : ℕ}
    {Obar : Set (Submodule F V)} (e : V ≃ₗ[F] W) :
    IsDualPseudoOval F n (Submodule.map (e : V →ₗ[F] W) '' Obar) ↔ IsDualPseudoOval F n Obar := by
  refine ⟨fun h ↦ ?_, fun h ↦ @IsDualPseudoOval.map_linearEquiv F V _ _ _ _ W _ _ n Obar e h⟩
  have himg : Submodule.map (e.symm : W →ₗ[F] V) '' (Submodule.map (e : V →ₗ[F] W) '' Obar) =
      Obar := Set.ext fun H ↦ ⟨by rintro ⟨K, ⟨L, hL, rfl⟩, rfl⟩; convert hL; ext; simp,
        fun hH ↦ ⟨_, ⟨H, hH, rfl⟩, by ext; simp⟩⟩
  exact himg ▸ @IsDualPseudoOval.map_linearEquiv F W _ _ _ _ V _ _ n _ e.symm h

private lemma existsUnique_ne_of_injective_of_card_succ {J A : Type*} [Finite J] [Finite A]
    (φ : J → A) (hφ : Function.Injective φ) (hcard : Nat.card J + 1 = Nat.card A) :
    ∃! a : A, ∀ j : J, φ j ≠ a := by
  classical
  cases nonempty_fintype J; cases nonempty_fintype A
  simp only [Nat.card_eq_fintype_card] at hcard
  have hc : (Finset.univ \ Finset.univ.image φ).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ hφ, Finset.card_univ]; omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hc
  have hmem (a : A) : (∀ j : J, φ j ≠ a) ↔ a = a₀ := by
    simpa [Finset.mem_sdiff, Finset.mem_image] using congrArg (a ∈ ·) ha₀
  exact ⟨a₀, (hmem a₀).mpr rfl, fun a ha ↦ (hmem a).mp ha⟩

variable {n : ℕ} {Obar : Set (Submodule F V)}
/-- The ambient space $V$ of a dual pseudo-oval is finite-dimensional over $F$. -/
lemma IsDualPseudoOval.finiteDimensional [h : IsDualPseudoOval F n Obar] : FiniteDimensional F V :=
  FiniteDimensional.of_finrank_pos (by have := h.pos; rw [h.finrank_eq]; omega)

/-- The parameter power $|F|^n$ of a dual pseudo-oval is at least $2$. -/
lemma IsDualPseudoOval.two_le_pow_card [h : IsDualPseudoOval F n Obar] : 2 ≤ Nat.card F ^ n := by
  have hF : 2 ≤ Nat.card F := by
    cases nonempty_fintype F; have := Fintype.one_lt_card (α := F)
    simp only [Nat.card_eq_fintype_card]; omega
  exact hF.trans (Nat.le_self_pow h.pos.ne' (Nat.card F))

/-- A dual pseudo-oval contains at least three subspaces. -/
lemma IsDualPseudoOval.three_le_card [h : IsDualPseudoOval F n Obar] : 3 ≤ Nat.card Obar := by
  have := h.two_le_pow_card; rw [h.card_eq]; omega

/-- A dual pseudo-oval is a finite set of subspaces. -/
lemma IsDualPseudoOval.finite_obar [h : IsDualPseudoOval F n Obar] : Finite Obar :=
  Nat.finite_of_card_ne_zero (by have := h.three_le_card; omega)

/-- Every dual pseudo-oval contains three pairwise distinct subspaces. -/
lemma IsDualPseudoOval.exists_three_lines [h : IsDualPseudoOval F n Obar] :
    ∃ l₁ l₂ l₃ : Obar, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
  classical
  have : Finite Obar := h.finite_obar; cases nonempty_fintype Obar
  have hc : 3 ≤ Fintype.card Obar := by
    have := h.three_le_card; rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨l₁, _, l₂, _, l₃, _, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card.mp (by rw [Finset.card_univ]; omega : 2 < (Finset.univ : Finset Obar).card)
  exact ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃⟩

/-- Every subspace $H$ in a dual pseudo-oval of parameter $n$ has quotient dimension
$\dim_F(V / H) = n$. -/
lemma IsDualPseudoOval.finrank_quotient_eq [h : IsDualPseudoOval F n Obar]
    {H : Submodule F V} (hH : H ∈ Obar) : Module.finrank F (V ⧸ H) = n := by
  have : FiniteDimensional F V := h.finiteDimensional
  have hsum := H.finrank_quotient_add_finrank
  rw [h.finrank_mem hH, h.finrank_eq] at hsum; omega

/-- Any two distinct subspaces $H_1 \neq H_2$ in a dual pseudo-oval of parameter $n$ satisfy
$\dim_F(H_1 \sqcap H_2) = n$. -/
theorem IsDualPseudoOval.finrank_inf_eq [h : IsDualPseudoOval F n Obar]
    {H₁ H₂ : Submodule F V} (h₁ : H₁ ∈ Obar) (h₂ : H₂ ∈ Obar) (h₁₂ : H₁ ≠ H₂) :
    Module.finrank F ↥(H₁ ⊓ H₂) = n := by
  have : FiniteDimensional F V := h.finiteDimensional
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h.exists_three_lines
  obtain ⟨H₃, h₃, h₃₁, h₃₂⟩ : ∃ H₃ ∈ Obar, H₃ ≠ H₁ ∧ H₃ ≠ H₂ := by
    by_cases ha : a.1 ≠ H₁ ∧ a.1 ≠ H₂; · exact ⟨a.1, a.2, ha⟩
    by_cases hb : b.1 ≠ H₁ ∧ b.1 ≠ H₂; · exact ⟨b.1, b.2, hb⟩
    rw [not_and_or, not_ne_iff, not_ne_iff] at ha hb
    refine ⟨c.1, c.2, fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> rcases ha with ha | ha <;>
      rcases hb with hb | hb <;>
      first | exact hab (Subtype.ext (ha.trans hb.symm))
            | exact hac (Subtype.ext (ha.trans hc.symm))
            | exact hbc (Subtype.ext (hb.trans hc.symm))
  have hg₁ := Submodule.finrank_sup_add_finrank_inf_eq (H₁ ⊓ H₂) H₃
  rw [h.inf_inf_eq_bot h₁ h₂ h₃ h₁₂ h₃₁.symm h₃₂.symm, finrank_bot, add_zero,
    h.finrank_mem h₃] at hg₁
  have hle₁ : Module.finrank F ↥((H₁ ⊓ H₂) ⊔ H₃) ≤ 3 * n :=
    h.finrank_eq ▸ Submodule.finrank_le ((H₁ ⊓ H₂) ⊔ H₃)
  have hg₂ := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  rw [h.finrank_mem h₁, h.finrank_mem h₂] at hg₂
  have hle₂ : Module.finrank F ↥(H₁ ⊔ H₂) ≤ 3 * n := h.finrank_eq ▸ Submodule.finrank_le (H₁ ⊔ H₂)
  omega

/-- Distinct subspaces $H_1 \neq H_2$ in a dual pseudo-oval span $V$ ($H_1 \sqcup H_2 = \top$). -/
theorem IsDualPseudoOval.sup_eq_top [h : IsDualPseudoOval F n Obar]
    {H₁ H₂ : Submodule F V} (h₁ : H₁ ∈ Obar) (h₂ : H₂ ∈ Obar) (h₁₂ : H₁ ≠ H₂) : H₁ ⊔ H₂ = ⊤ := by
  have : FiniteDimensional F V := h.finiteDimensional
  have hg := Submodule.finrank_sup_add_finrank_inf_eq H₁ H₂
  rw [h.finrank_inf_eq h₁ h₂ h₁₂, h.finrank_mem h₁, h.finrank_mem h₂] at hg
  exact Submodule.eq_top_of_finrank_eq (by rw [h.finrank_eq]; omega)

private lemma existsUnique_circle_dualPseudoOval [h : IsDualPseudoOval F n Obar]
    {p₁ p₂ p₃ : DualPseudoOvalPoint Obar}
    (h₁₂ : ∀ l : Obar, ¬ (p₁ ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l ∧
      p₂ ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l))
    (h₁₃ : ∀ l : Obar, ¬ (p₁ ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l ∧
      p₃ ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l))
    (h₂₃ : ∀ l : Obar, ¬ (p₂ ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l ∧
      p₃ ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l)) :
    ∃! c : V, p₁ ∈ (dualPseudoOvalLaguerrePlane Obar).circleSet c ∧
      p₂ ∈ (dualPseudoOvalLaguerrePlane Obar).circleSet c ∧
      p₃ ∈ (dualPseudoOvalLaguerrePlane Obar).circleSet c := by
  have : FiniteDimensional F V := h.finiteDimensional
  have hl₁₂ : p₁.1.1 ≠ p₂.1.1 := fun he ↦ h₁₂ p₁.1 ⟨rfl, Subtype.ext he.symm⟩
  have hl₁₃ : p₁.1.1 ≠ p₃.1.1 := fun he ↦ h₁₃ p₁.1 ⟨rfl, Subtype.ext he.symm⟩
  have hl₂₃ : p₂.1.1 ≠ p₃.1.1 := fun he ↦ h₂₃ p₂.1 ⟨rfl, Subtype.ext he.symm⟩
  let Φ : V →ₗ[F] (V ⧸ p₁.1.1) × (V ⧸ p₂.1.1) × (V ⧸ p₃.1.1) :=
    LinearMap.prod p₁.1.1.mkQ (LinearMap.prod p₂.1.1.mkQ p₃.1.1.mkQ)
  have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun v hv ↦ by
    have hv' : p₁.1.1.mkQ v = 0 ∧ p₂.1.1.mkQ v = 0 ∧ p₃.1.1.mkQ v = 0 := by
      simpa [Φ, LinearMap.mem_ker, Prod.ext_iff] using hv
    have hmem : v ∈ p₁.1.1 ⊓ p₂.1.1 ⊓ p₃.1.1 :=
      ⟨⟨by simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv'.1,
        by simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv'.2.1⟩,
       by simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv'.2.2⟩
    rwa [h.inf_inf_eq_bot p₁.1.2 p₂.1.2 p₃.1.2 hl₁₂ hl₁₃ hl₂₃] at hmem
  have hdim : Module.finrank F V =
      Module.finrank F ((V ⧸ p₁.1.1) × (V ⧸ p₂.1.1) × (V ⧸ p₃.1.1)) := by
    rw [Module.finrank_prod, Module.finrank_prod, h.finrank_quotient_eq p₁.1.2,
      h.finrank_quotient_eq p₂.1.2, h.finrank_quotient_eq p₃.1.2, h.finrank_eq]; omega
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    (p₁.2, p₂.2, p₃.2)
  have hc' : p₁.1.1.mkQ c = p₁.2 ∧ p₂.1.1.mkQ c = p₂.2 ∧ p₃.1.1.mkQ c = p₃.2 := by
    simpa [Φ, Prod.ext_iff] using hc
  exact ⟨c, hc', fun c' ⟨h₁, h₂, h₃⟩ ↦ hinj (by
    simp only [dualPseudoOvalLaguerrePlane_circleSet, mem_dualPseudoOvalCircleSet_iff] at h₁ h₂ h₃
    simp [Φ, h₁, h₂, h₃, hc'.1, hc'.2.1, hc'.2.2])⟩

private lemma existsUnique_tangentCircle_dualPseudoOval [h : IsDualPseudoOval F n Obar]
    {c₀ : V} {p q : DualPseudoOvalPoint Obar}
    (hp : p ∈ (dualPseudoOvalLaguerrePlane Obar).circleSet c₀)
    (hnc : ∀ l : Obar, ¬ (p ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l ∧
      q ∈ (dualPseudoOvalLaguerrePlane Obar).lineSet l))
    (hq : q ∉ (dualPseudoOvalLaguerrePlane Obar).circleSet c₀) :
    ∃! c' : V, p ∈ (dualPseudoOvalLaguerrePlane Obar).circleSet c' ∧
      q ∈ (dualPseudoOvalLaguerrePlane Obar).circleSet c' ∧
      (dualPseudoOvalLaguerrePlane Obar).circleSet c' ∩
        (dualPseudoOvalLaguerrePlane Obar).circleSet c₀ = {p} := by
  have : FiniteDimensional F V := h.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite Obar := h.finite_obar
  rcases p with ⟨H₀, y₀⟩; rcases q with ⟨H₁, y₁⟩
  simp only [dualPseudoOvalLaguerrePlane_circleSet, mem_dualPseudoOvalCircleSet_iff] at hp hq ⊢
  have h₀₁ : H₀ ≠ H₁ := fun he ↦ hnc H₀ ⟨rfl, he.symm⟩
  have h₀₁_sub : H₀.1 ≠ H₁.1 := fun he ↦ h₀₁ (Subtype.ext he)
  let u : V ⧸ H₁.1 := y₁ - H₁.1.mkQ c₀
  have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  let f₀₁ : H₀.1 →ₗ[F] V ⧸ H₁.1 := H₁.1.mkQ.comp H₀.1.subtype
  have hf₀₁_surj : Function.Surjective f₀₁ := fun z ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective H₁.1 z
    have hv : v ∈ H₀.1 ⊔ H₁.1 := by rw [h.sup_eq_top H₀.2 H₁.2 h₀₁_sub]; trivial
    obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨⟨v₀, hv₀⟩, by
      have hv₁' : H₁.1.mkQ v₁ = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hv₁
      change H₁.1.mkQ v₀ = H₁.1.mkQ (v₀ + v₁); rw [map_add, hv₁', add_zero]⟩
  obtain ⟨d₀, hd₀⟩ := hf₀₁_surj u
  let A := { d : H₀.1 // f₀₁ d = u }
  let eA : LinearMap.ker f₀₁ ≃ A :=
    ⟨fun k ↦ ⟨k.1 + d₀, by rw [map_add, LinearMap.mem_ker.mp k.2, zero_add, hd₀]⟩,
     fun a ↦ ⟨a.1 - d₀, LinearMap.mem_ker.mpr (by rw [map_sub, a.2, hd₀, sub_self])⟩,
     fun k ↦ Subtype.ext (add_sub_cancel_right k.1 d₀), fun a ↦ Subtype.ext (sub_add_cancel a.1 d₀)⟩
  let eKer : LinearMap.ker f₀₁ ≃ₗ[F] ↥(H₀.1 ⊓ H₁.1) :=
    { toFun := fun k ↦ ⟨k.1.1, k.1.2, by
        have hk : H₁.1.mkQ k.1.1 = 0 := LinearMap.mem_ker.mp k.2
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hk⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, LinearMap.mem_ker.mpr (by
        change H₁.1.mkQ x.1 = 0; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact x.2.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcardA : Nat.card A = Nat.card F ^ n := by
    rw [← Nat.card_congr eA, Nat.card_congr eKer.toEquiv, Module.natCard_eq_pow_finrank (K := F),
      h.finrank_inf_eq H₀.2 H₁.2 h₀₁_sub]
  let J := { H : Obar // H ≠ H₀ ∧ H ≠ H₁ }
  have hcardJ : Nat.card J + 1 = Nat.card F ^ n := by
    classical
    cases nonempty_fintype Obar
    have hO : Fintype.card Obar = Nat.card F ^ n + 1 := by
      simpa [Nat.card_eq_fintype_card] using h.card_eq
    let sJ : Finset Obar := (Finset.univ.erase H₀).erase H₁
    let eJ : J ≃ sJ :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, Finset.mem_erase.mpr ⟨j.2.1, Finset.mem_univ _⟩⟩⟩,
       fun x ↦ ⟨x.1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.2)).1,
         (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eJ, Nat.card_eq_fintype_card, Fintype.card_coe]
    change sJ.card + 1 = Nat.card F ^ n
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h₀₁.symm, Finset.mem_univ H₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ H₀), Finset.card_univ, hO]
    have := h.two_le_pow_card; omega
  have hg_bij (j : J) : Function.Bijective (H₁.1.mkQ.comp (H₀.1 ⊓ j.1.1).subtype) := by
    have hj₀ : H₀.1 ≠ j.1.1 := fun he ↦ j.2.1 (Subtype.ext he.symm)
    have hj₁ : j.1.1 ≠ H₁.1 := fun he ↦ j.2.2 (Subtype.ext he)
    have hinj : Function.Injective (H₁.1.mkQ.comp (H₀.1 ⊓ j.1.1).subtype) :=
      LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦ Subtype.ext <| by
        have hm : x.1 ∈ H₀.1 ⊓ j.1.1 ⊓ H₁.1 :=
          ⟨x.2, by simpa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            using hx⟩
        rwa [h.inf_inf_eq_bot H₀.2 j.1.2 H₁.2 hj₀ h₀₁_sub hj₁] at hm
    have hdim : Module.finrank F ↥(H₀.1 ⊓ j.1.1) = Module.finrank F (V ⧸ H₁.1) := by
      rw [h.finrank_inf_eq H₀.2 j.1.2 hj₀, h.finrank_quotient_eq H₁.2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let φ : J → A := fun j ↦
    ⟨⟨(Classical.choose ((hg_bij j).2 u)).1, (Classical.choose ((hg_bij j).2 u)).2.1⟩,
      Classical.choose_spec ((hg_bij j).2 u)⟩
  have hφ_mem (j : J) : (φ j).1.1 ∈ j.1.1 := (Classical.choose ((hg_bij j).2 u)).2.2
  have hφ_iff (a : A) (j : J) : φ j = a ↔ a.1.1 ∈ j.1.1 := by
    refine ⟨fun he ↦ he ▸ hφ_mem j, fun hj ↦ Subtype.ext <| Subtype.ext ?_⟩
    let x' : ↥(H₀.1 ⊓ j.1.1) := ⟨a.1.1, a.1.2, hj⟩
    have hx' : (H₁.1.mkQ.comp (H₀.1 ⊓ j.1.1).subtype) x' = u := a.2
    exact congrArg (fun z : ↥(H₀.1 ⊓ j.1.1) ↦ z.1)
      ((hg_bij j).1 ((Classical.choose_spec ((hg_bij j).2 u)).trans hx'.symm))
  have hφ_inj : Function.Injective φ := fun j₁ j₂ he ↦ by_contra fun hne ↦ by
    have hm : (φ j₁).1.1 ∈ H₀.1 ⊓ j₁.1.1 ⊓ j₂.1.1 := ⟨⟨(φ j₁).1.2, hφ_mem j₁⟩, he ▸ hφ_mem j₂⟩
    rw [h.inf_inf_eq_bot H₀.2 j₁.1.2 j₂.1.2 (fun e ↦ j₁.2.1 (Subtype.ext e.symm))
      (fun e ↦ j₂.2.1 (Subtype.ext e.symm)) (fun e ↦ hne (Subtype.ext (Subtype.ext e))),
      Submodule.mem_bot] at hm
    exact hu (by simpa [f₀₁, hm] using (φ j₁).2.symm)
  obtain ⟨a₀, ha₀, ha₀_uniq⟩ :=
    existsUnique_ne_of_injective_of_card_succ φ hφ_inj (hcardJ.trans hcardA.symm)
  have htan_iff (c' : V) : (H₀.1.mkQ c' = y₀ ∧ H₁.1.mkQ c' = y₁ ∧
      (dualPseudoOvalLaguerrePlane Obar).circleSet c' ∩
        (dualPseudoOvalLaguerrePlane Obar).circleSet c₀ = {⟨H₀, y₀⟩}) ↔
      ∃ a : A, c' = a.1.1 + c₀ ∧ ∀ j : J, φ j ≠ a := by
    refine ⟨fun ⟨hc₀', hc₁', hinter⟩ ↦ ?_, fun ⟨a, hc', ha⟩ ↦ ?_⟩
    · have hdH₀ : c' - c₀ ∈ H₀.1 := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hc₀', hp, sub_self]
      refine ⟨⟨⟨c' - c₀, hdH₀⟩, by simp [f₀₁, u, map_sub, hc₁']⟩, (sub_add_cancel c' c₀).symm,
        fun j hj ↦ ?_⟩
      have hq_j : j.1.1.mkQ c' = j.1.1.mkQ c₀ := by
        rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (hφ_iff _ j).mp hj
      have hin : (⟨j.1, j.1.1.mkQ c₀⟩ : DualPseudoOvalPoint Obar) ∈
          (dualPseudoOvalLaguerrePlane Obar).circleSet c' ∩
            (dualPseudoOvalLaguerrePlane Obar).circleSet c₀ := ⟨hq_j, rfl⟩
      rw [hinter, Set.mem_singleton_iff] at hin
      exact j.2.1 (congrArg Sigma.fst hin)
    · subst hc'
      have haH₀ : H₀.1.mkQ a.1.1 = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact a.1.2
      have haH₁ : H₁.1.mkQ a.1.1 = u := a.2
      refine ⟨by rw [map_add, haH₀, zero_add, hp],
        by rw [map_add, haH₁]; exact sub_add_cancel y₁ (H₁.1.mkQ c₀), Set.ext fun ⟨H, y⟩ ↦ ?_⟩
      simp only [Set.mem_inter_iff, dualPseudoOvalLaguerrePlane_circleSet,
        mem_dualPseudoOvalCircleSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, by rintro ⟨⟩; exact ⟨by rw [map_add, haH₀, zero_add, hp], hp⟩⟩
      have hmemH : a.1.1 ∈ H.1 := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
        exact add_right_cancel (by rw [← map_add, hy₁, zero_add, hy₂] :
          H.1.mkQ a.1.1 + H.1.mkQ c₀ = 0 + H.1.mkQ c₀)
      by_cases hH₀ : H = H₀
      · subst hH₀; exact Sigma.ext rfl (heq_of_eq (hy₂.symm.trans hp))
      · by_cases hH₁ : H = H₁
        · subst hH₁; exfalso
          have ha0 : H.1.mkQ a.1.1 = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmemH
          exact hu (haH₁.symm.trans ha0)
        · exact (ha ⟨H, hH₀, hH₁⟩ ((hφ_iff a ⟨H, hH₀, hH₁⟩).mpr hmemH)).elim
  refine ⟨a₀.1.1 + c₀, (htan_iff _).mpr ⟨a₀, rfl, ha₀⟩, fun c' hc' ↦ ?_⟩
  obtain ⟨a, rfl, ha⟩ := (htan_iff c').mp hc'; rw [ha₀_uniq a ha]

/-- Every dual pseudo-oval `Obar` over a finite field $F$ induces a Laguerre plane satisfying
`LaguerrePlane.IsLaguerrePlane`. -/
theorem IsDualPseudoOval.isLaguerrePlane_dualPseudoOvalLaguerrePlane
    [h : IsDualPseudoOval F n Obar] : (dualPseudoOvalLaguerrePlane Obar).IsLaguerrePlane := by
  have : FiniteDimensional F V := h.finiteDimensional
  rw [(dualPseudoOvalLaguerrePlane Obar).isLaguerrePlane_iff]
  refine ⟨fun p ↦ ⟨p.1, rfl, fun _ hl ↦ hl.symm⟩,
    fun c H ↦ ⟨⟨H, H.1.mkQ c⟩, ⟨rfl, rfl⟩, fun ⟨_, _⟩ ⟨hc, hH⟩ ↦ by
      cases hH; exact Sigma.ext rfl (heq_of_eq hc.symm)⟩,
    fun {_ _ _} h₁₂ h₁₃ h₂₃ ↦ existsUnique_circle_dualPseudoOval (n := n) h₁₂ h₁₃ h₂₃,
    fun {_ _ _} hp hnc hq ↦ existsUnique_tangentCircle_dualPseudoOval (n := n) hp hnc hq,
    ?_, h.exists_three_lines⟩
  obtain ⟨l₀, _, _, _, _, _⟩ := h.exists_three_lines
  have hqcard : 2 ≤ Nat.card (V ⧸ l₀.1) := by
    rw [Module.natCard_eq_pow_finrank (K := F), h.finrank_quotient_eq l₀.2]; exact h.two_le_pow_card
  have : Finite (V ⧸ l₀.1) := Module.finite_of_finite F
  have : Nontrivial (V ⧸ l₀.1) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne (0 : V ⧸ l₀.1)
  exact ⟨0, ⟨l₀, y⟩, by simp [hy.symm]⟩

/-- For any dual pseudo-oval `Obar` of parameter $n$ over $F$,
`LaguerrePlane.dualPseudoOvalLaguerrePlane` has finite order $|F|^n$. -/
theorem IsDualPseudoOval.dualPseudoOvalLaguerrePlane_hasOrder [h : IsDualPseudoOval F n Obar] :
    (dualPseudoOvalLaguerrePlane Obar).HasOrder (Nat.card F ^ n) := by
  have hLP := h.isLaguerrePlane_dualPseudoOvalLaguerrePlane
  exact (dualPseudoOvalLaguerrePlane Obar).hasOrder_iff.mpr
    ⟨fun c ↦ (Nat.card_congr ((dualPseudoOvalLaguerrePlane Obar).circleEquivLine hLP c)).trans
      h.card_eq, h.two_le_pow_card⟩

/-- Converse Steinke / Casse–Thas–Wild theorem: if $0 < n$, $\dim_F(V) = 3n$, every
$H \in \overline{\mathcal{O}}$ has dimension $2n$, and `dualPseudoOvalLaguerrePlane Obar` is a
Laguerre plane of order $|F|^n$, then `Obar` is a dual pseudo-oval of parameter $n$. -/
theorem isDualPseudoOval_of_isLaguerrePlane (hn : 0 < n) (hV : Module.finrank F V = 3 * n)
    (hmem : ∀ ⦃H : Submodule F V⦄, H ∈ Obar → Module.finrank F H = 2 * n)
    (hLP : (dualPseudoOvalLaguerrePlane Obar).IsLaguerrePlane)
    (hord : (dualPseudoOvalLaguerrePlane Obar).HasOrder (Nat.card F ^ n)) :
    IsDualPseudoOval F n Obar where
  pos := hn
  card_eq := hord.card_line hLP
  finrank_eq := hV
  finrank_mem := hmem
  inf_inf_eq_bot H₁ h₁ H₂ h₂ H₃ h₃ h₁₂ h₁₃ h₂₃ := eq_bot_iff.mpr fun v ⟨⟨hv₁, hv₂⟩, hv₃⟩ ↦ by
    let LP := dualPseudoOvalLaguerrePlane Obar
    let p₁ : DualPseudoOvalPoint Obar := ⟨⟨H₁, h₁⟩, 0⟩
    let p₂ : DualPseudoOvalPoint Obar := ⟨⟨H₂, h₂⟩, 0⟩
    let p₃ : DualPseudoOvalPoint Obar := ⟨⟨H₃, h₃⟩, 0⟩
    have hp₁ : p₁ ∈ LP.lineSet ⟨H₁, h₁⟩ := rfl
    have hp₂ : p₂ ∈ LP.lineSet ⟨H₂, h₂⟩ := rfl
    have hp₃ : p₃ ∈ LP.lineSet ⟨H₃, h₃⟩ := rfl
    obtain ⟨_, _, huniq⟩ := LP.existsUnique_circle_of_not_collinear hLP
      (LP.not_collinear_of_mem_lineSet_of_ne hLP (fun e ↦ h₁₂ (congrArg Subtype.val e)) hp₁ hp₂)
      (LP.not_collinear_of_mem_lineSet_of_ne hLP (fun e ↦ h₁₃ (congrArg Subtype.val e)) hp₁ hp₃)
      (LP.not_collinear_of_mem_lineSet_of_ne hLP (fun e ↦ h₂₃ (congrArg Subtype.val e)) hp₂ hp₃)
    exact (huniq v ⟨by simpa [LP, p₁, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv₁,
      by simpa [LP, p₂, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv₂,
      by simpa [LP, p₃, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hv₃⟩).trans
      (huniq 0 (by simp [LP, p₁, p₂, p₃])).symm

/-- Equivalence between `IsDualPseudoOval` and `dualPseudoOvalLaguerrePlane` being a Laguerre plane
of order $|F|^n$ for $2n$-dimensional subspaces of a $3n$-dimensional space over finite $F$. -/
theorem isDualPseudoOval_iff_isLaguerrePlane_and_hasOrder (hn : 0 < n)
    (hV : Module.finrank F V = 3 * n)
    (hmem : ∀ ⦃H : Submodule F V⦄, H ∈ Obar → Module.finrank F H = 2 * n) :
    IsDualPseudoOval F n Obar ↔ (dualPseudoOvalLaguerrePlane Obar).IsLaguerrePlane ∧
      (dualPseudoOvalLaguerrePlane Obar).HasOrder (Nat.card F ^ n) :=
  ⟨fun h ↦ ⟨@IsDualPseudoOval.isLaguerrePlane_dualPseudoOvalLaguerrePlane F V _ _ _ _ n Obar h,
      @IsDualPseudoOval.dualPseudoOvalLaguerrePlane_hasOrder F V _ _ _ _ n Obar h⟩,
   fun ⟨hLP, hord⟩ ↦ isDualPseudoOval_of_isLaguerrePlane hn hV hmem hLP hord⟩

end LaguerrePlane
end DualPseudoOval

section OrderTwoDualPseudoOval
namespace LaguerrePlane

/-- Canonical bijection between `Bool` and $\mathbb{Z}/2\mathbb{Z}$ (`ZMod` $2$). -/
def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by revert x; decide

lemma boolEquivZModTwo_def : (boolEquivZModTwo : Bool → ZMod 2) = fun b ↦ if b then 1 else 0 := rfl

@[simp, grind =] lemma boolEquivZModTwo_apply (b : Bool) :
    boolEquivZModTwo b = if b then 1 else 0 := rfl

@[simp, grind =] lemma boolEquivZModTwo_symm_apply (x : ZMod 2) :
    boolEquivZModTwo.symm x = decide (x = 1) := rfl

/-- Coordinate projection $(\mathbb{Z}/2\mathbb{Z})^3 \to \mathbb{Z}/2\mathbb{Z}$ at $l$. -/
def orderTwoProj (l : Fin 3) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj l

lemma orderTwoProj_def (l : Fin 3) : orderTwoProj l = LinearMap.proj l := rfl

@[simp, grind =] lemma orderTwoProj_apply (l : Fin 3) (v : Fin 3 → ZMod 2) :
    orderTwoProj l v = v l := rfl

/-- Coordinate hyperplane $\ker(\pi_l) \le (\mathbb{Z}/2\mathbb{Z})^3$ at $l \in \{0, 1, 2\}$. -/
def orderTwoLineSubspace (l : Fin 3) : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  LinearMap.ker (orderTwoProj l)

lemma orderTwoLineSubspace_def (l : Fin 3) :
    orderTwoLineSubspace l = LinearMap.ker (orderTwoProj l) := rfl

@[simp, grind =] lemma mem_orderTwoLineSubspace_iff {l : Fin 3} {v : Fin 3 → ZMod 2} :
    v ∈ orderTwoLineSubspace l ↔ v l = 0 := Iff.rfl

/-- The coordinate hyperplane assignment `LaguerrePlane.orderTwoLineSubspace` is injective. -/
theorem orderTwoLineSubspace_injective : Function.Injective orderTwoLineSubspace := by
  intro l₁ l₂ h; by_contra hne
  have hv₁ : (fun i : Fin 3 ↦ if i = l₁ then (0 : ZMod 2) else 1) ∈ orderTwoLineSubspace l₁ := by
    simp
  rw [h, mem_orderTwoLineSubspace_iff] at hv₁
  simp only [ite_eq_left_iff, one_ne_zero, imp_false, Decidable.not_not] at hv₁
  exact hne hv₁.symm

/-- Every coordinate projection `LaguerrePlane.orderTwoProj` is surjective. -/
lemma orderTwoProj_surjective (l : Fin 3) : Function.Surjective (orderTwoProj l) :=
  fun x ↦ ⟨fun _ ↦ x, rfl⟩

/-- Canonical linear equivalence between the quotient by `orderTwoLineSubspace` and `ZMod` $2$. -/
noncomputable def orderTwoQuotEquiv (l : Fin 3) :
    ((Fin 3 → ZMod 2) ⧸ orderTwoLineSubspace l) ≃ₗ[ZMod 2] ZMod 2 :=
  LinearMap.quotKerEquivOfSurjective (orderTwoProj l) (orderTwoProj_surjective l)

lemma orderTwoQuotEquiv_def (l : Fin 3) : orderTwoQuotEquiv l =
    LinearMap.quotKerEquivOfSurjective (orderTwoProj l) (orderTwoProj_surjective l) := rfl

@[simp, grind =] lemma orderTwoQuotEquiv_mk (l : Fin 3) (v : Fin 3 → ZMod 2) :
    orderTwoQuotEquiv l (Submodule.Quotient.mk v) = v l := rfl

/-- Coordinate-hyperplane dual pseudo-oval family in $(\mathbb{Z}/2\mathbb{Z})^3$. -/
def orderTwoDualPseudoOval : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
  Set.range orderTwoLineSubspace

lemma orderTwoDualPseudoOval_def : orderTwoDualPseudoOval = Set.range orderTwoLineSubspace := rfl

/-- Membership in `LaguerrePlane.orderTwoDualPseudoOval` holds iff a subspace is one of the three
coordinate hyperplanes `LaguerrePlane.orderTwoLineSubspace`. -/
@[grind =] lemma mem_orderTwoDualPseudoOval_iff {H : Submodule (ZMod 2) (Fin 3 → ZMod 2)} :
    H ∈ orderTwoDualPseudoOval ↔ ∃ l : Fin 3, orderTwoLineSubspace l = H := Iff.rfl

/-- Bijection between `Fin 3` and `orderTwoDualPseudoOval` via `orderTwoLineSubspace`. -/
noncomputable def orderTwoDualPseudoOvalLineEquiv : Fin 3 ≃ orderTwoDualPseudoOval :=
  Equiv.ofInjective orderTwoLineSubspace orderTwoLineSubspace_injective

lemma orderTwoDualPseudoOvalLineEquiv_def : orderTwoDualPseudoOvalLineEquiv =
    Equiv.ofInjective orderTwoLineSubspace orderTwoLineSubspace_injective := rfl

@[simp, grind =] lemma coe_orderTwoDualPseudoOvalLineEquiv_apply (l : Fin 3) :
    (orderTwoDualPseudoOvalLineEquiv l : Submodule (ZMod 2) (Fin 3 → ZMod 2)) =
      orderTwoLineSubspace l := rfl

/-- Point bijection between `Fin 3 × Bool` and `DualPseudoOvalPoint orderTwoDualPseudoOval`. -/
noncomputable def orderTwoDualPseudoOvalPointEquiv :
    Fin 3 × Bool ≃ DualPseudoOvalPoint orderTwoDualPseudoOval :=
  (Equiv.sigmaEquivProd (Fin 3) Bool).symm.trans <|
    Equiv.sigmaCongr orderTwoDualPseudoOvalLineEquiv fun l ↦
      boolEquivZModTwo.trans (orderTwoQuotEquiv l).symm.toEquiv

lemma orderTwoDualPseudoOvalPointEquiv_def : orderTwoDualPseudoOvalPointEquiv =
    ((Equiv.sigmaEquivProd (Fin 3) Bool).symm.trans <|
      Equiv.sigmaCongr orderTwoDualPseudoOvalLineEquiv fun l ↦
        boolEquivZModTwo.trans (orderTwoQuotEquiv l).symm.toEquiv) := rfl

@[simp, grind =] lemma orderTwoDualPseudoOvalPointEquiv_apply (p : Fin 3 × Bool) :
    orderTwoDualPseudoOvalPointEquiv p =
      ⟨orderTwoDualPseudoOvalLineEquiv p.1,
        (orderTwoQuotEquiv p.1).symm (boolEquivZModTwo p.2)⟩ := rfl

/-- Canonical `LaguerrePlane.Iso` between `orderTwoLaguerrePlane` and
`dualPseudoOvalLaguerrePlane orderTwoDualPseudoOval`. -/
@[simps] noncomputable def orderTwoDualPseudoOvalIso :
    orderTwoLaguerrePlane.Iso (dualPseudoOvalLaguerrePlane orderTwoDualPseudoOval) where
  pointEquiv := orderTwoDualPseudoOvalPointEquiv
  lineEquiv := orderTwoDualPseudoOvalLineEquiv
  circleEquiv := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo

lemma orderTwoDualPseudoOvalIso_def : orderTwoDualPseudoOvalIso =
    ⟨orderTwoDualPseudoOvalPointEquiv, orderTwoDualPseudoOvalLineEquiv,
      Equiv.piCongrRight fun _ ↦ boolEquivZModTwo⟩ := rfl

/-- `LaguerrePlane.orderTwoDualPseudoOvalIso` is a `LaguerrePlane.IsIso` isomorphism. -/
theorem isIso_orderTwoDualPseudoOvalIso :
    orderTwoLaguerrePlane.IsIso (dualPseudoOvalLaguerrePlane orderTwoDualPseudoOval)
      orderTwoDualPseudoOvalIso := by
  refine ⟨fun ⟨l', b⟩ l ↦ by simp [mem_orderTwoLaguerrePlane_lineSet], fun ⟨l, b⟩ c ↦ ?_⟩
  simp only [dualPseudoOvalLaguerrePlane_circleSet, mem_dualPseudoOvalCircleSet_iff,
    orderTwoDualPseudoOvalIso_pointEquiv, orderTwoDualPseudoOvalIso_circleEquiv,
    orderTwoDualPseudoOvalPointEquiv_apply, mem_orderTwoLaguerrePlane_circleSet]
  change (orderTwoLineSubspace l).mkQ ((Equiv.piCongrRight fun _ ↦ boolEquivZModTwo) c) =
      (orderTwoQuotEquiv l).symm (boolEquivZModTwo b) ↔ b = c l
  rw [(orderTwoQuotEquiv l).eq_symm_apply, Submodule.mkQ_apply, orderTwoQuotEquiv_mk,
    Equiv.piCongrRight_apply, Pi.map_apply, boolEquivZModTwo.injective.eq_iff, eq_comm]

/-- `orderTwoDualPseudoOval` is a dual pseudo-oval of parameter $1$ over `ZMod` $2$. -/
scoped instance instIsDualPseudoOvalOrderTwo :
    IsDualPseudoOval (ZMod 2) 1 orderTwoDualPseudoOval := by
  refine isDualPseudoOval_of_isLaguerrePlane Nat.zero_lt_one (by simp) ?_
    (isIso_orderTwoDualPseudoOvalIso.isLaguerrePlane_of_isIso isLaguerrePlane_orderTwoLaguerrePlane)
    ?_
  · rintro _ ⟨l, rfl⟩
    have hq : Module.finrank (ZMod 2) ((Fin 3 → ZMod 2) ⧸ orderTwoLineSubspace l) = 1 :=
      (orderTwoQuotEquiv l).finrank_eq.trans (Module.finrank_self (ZMod 2))
    have hsum := (orderTwoLineSubspace l).finrank_quotient_add_finrank
    have hV : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
    exact Nat.add_left_cancel (hsum.trans (by rw [hq, hV]))
  · rw [(dualPseudoOvalLaguerrePlane orderTwoDualPseudoOval).hasOrder_iff]
    obtain ⟨hc, _⟩ := orderTwoLaguerrePlane.hasOrder_iff.mp orderTwoLaguerrePlane_hasOrder
    refine ⟨fun c ↦ ?_, by simp⟩
    let ec : orderTwoLaguerrePlane.circleSet (orderTwoDualPseudoOvalIso.circleEquiv.symm c) ≃
        (dualPseudoOvalLaguerrePlane orderTwoDualPseudoOval).circleSet c :=
      orderTwoDualPseudoOvalIso.pointEquiv.subtypeEquiv fun p ↦ by
        have hm := isIso_orderTwoDualPseudoOvalIso.mem_circleSet_iff p
          (orderTwoDualPseudoOvalIso.circleEquiv.symm c)
        rw [orderTwoDualPseudoOvalIso.circleEquiv.apply_symm_apply] at hm; exact hm.symm
    rw [← Nat.card_congr ec, hc]; simp

/-- Non-tautology witness: `orderTwoDualPseudoOval` is not a dual pseudo-oval of parameter $2$. -/
theorem not_isDualPseudoOval_two_orderTwoDualPseudoOval :
    ¬ IsDualPseudoOval (ZMod 2) 2 orderTwoDualPseudoOval := fun h ↦ by
  have hV := h.finrank_eq; simp at hV

/-- Linear functionals parametrizing four planes through $\mathbb{Z}/3\mathbb{Z} \cdot e_2$. -/
def axialPencilLinear : Option (ZMod 3) → (Fin 3 → ZMod 3) →ₗ[ZMod 3] ZMod 3
  | none => LinearMap.proj 0
  | some a => a • LinearMap.proj 0 + LinearMap.proj 1

lemma axialPencilLinear_def (l : Option (ZMod 3)) : axialPencilLinear l = match l with
    | none => LinearMap.proj 0
    | some a => a • LinearMap.proj 0 + LinearMap.proj 1 := rfl

@[simp, grind =] lemma axialPencilLinear_none (v : Fin 3 → ZMod 3) :
    axialPencilLinear none v = v 0 := rfl

@[simp, grind =] lemma axialPencilLinear_some (a : ZMod 3) (v : Fin 3 → ZMod 3) :
    axialPencilLinear (some a) v = a * v 0 + v 1 := rfl

/-- Coaxial pencil of four planes in $(\mathbb{Z}/3\mathbb{Z})^3$ sharing a common line. -/
def axialPencilSubspaces : Set (Submodule (ZMod 3) (Fin 3 → ZMod 3)) :=
  Set.range fun l : Option (ZMod 3) ↦ LinearMap.ker (axialPencilLinear l)

lemma axialPencilSubspaces_def : axialPencilSubspaces =
    Set.range fun l : Option (ZMod 3) ↦ LinearMap.ker (axialPencilLinear l) := rfl

/-- Membership in `LaguerrePlane.axialPencilSubspaces` holds iff a subspace is the kernel of one
of the four linear functionals `LaguerrePlane.axialPencilLinear`. -/
@[grind =] lemma mem_axialPencilSubspaces_iff {H : Submodule (ZMod 3) (Fin 3 → ZMod 3)} :
    H ∈ axialPencilSubspaces ↔ ∃ l : Option (ZMod 3), LinearMap.ker (axialPencilLinear l) = H :=
  Iff.rfl

/-- Geometric non-tautology witness: `axialPencilSubspaces` fails `IsDualPseudoOval` of parameter
$1$ because all four planes share $(0, 0, 1) \neq 0$. -/
theorem not_isDualPseudoOval_axialPencilSubspaces :
    ¬ IsDualPseudoOval (ZMod 3) 1 axialPencilSubspaces := fun h ↦ by
  let H₀ := LinearMap.ker (axialPencilLinear none)
  let H₁ := LinearMap.ker (axialPencilLinear (some 0))
  let H₂ := LinearMap.ker (axialPencilLinear (some 1))
  have h₀₁ : H₀ ≠ H₁ := fun e ↦ by
    have hm : (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 3) else 0) ∈ H₁ := by simp [H₁]
    rw [← e] at hm; simp [H₀] at hm
  have h₀₂ : H₀ ≠ H₂ := fun e ↦ by
    have hm : (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 3) else if i = 1 then -1 else 0) ∈ H₂ := by
      simp [H₂]
    rw [← e] at hm; simp [H₀] at hm
  have h₁₂ : H₁ ≠ H₂ := fun e ↦ by
    have hm : (fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 3) else 0) ∈ H₁ := by simp [H₁]
    rw [e] at hm; simp [H₂] at hm
  have hbot := h.inf_inf_eq_bot ⟨none, rfl⟩ ⟨some 0, rfl⟩ ⟨some 1, rfl⟩ h₀₁ h₀₂ h₁₂
  let v : Fin 3 → ZMod 3 := fun i ↦ if i = 2 then 1 else 0
  have hv : v ∈ H₀ ⊓ H₁ ⊓ H₂ := ⟨⟨by simp [v, H₀], by simp [v, H₁]⟩, by simp [v, H₂]⟩
  rw [hbot, Submodule.mem_bot] at hv
  have hv2 : (1 : ZMod 3) = 0 := by simpa [v] using congr_fun hv 2
  exact one_ne_zero hv2

end LaguerrePlane
end OrderTwoDualPseudoOval
