module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction

/-!
# Mod-$m$ Galois–Tate Symbols on Milnor $K_2$ and Multiplicative Level Compatibility

For a field $F$ with separable closure $F^{\mathrm{s}}$ and absolute Galois group
$G_F = \mathrm{Gal}(F^{\mathrm{s}}/F)$, this module constructs the discrete continuous Galois
module $\mu_m^{\otimes 2} = \mu_m(F^{\mathrm{s}}) \otimes_{\mathbb{Z}/m\mathbb{Z}}
\mu_m(F^{\mathrm{s}})$ with diagonal $G_F$-action, proves that the Kummer cup pairing
$(a, b) \mapsto \kappa_m(a) \smile \kappa_m(b)$ is bi-additive and satisfies Tate's Steinberg
relation $(a, b)_{F, m} = 0$ for $(a : F) + (b : F) = 1$, descends via
`MilnorKTheory.steinbergSymbolAddEquiv` to the unmodded homomorphism
$h^{\mathrm{unmod}}_{F, m} : K_2^{\mathrm{M}}(F) \to H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$
and mod-$m$ Galois–Tate symbol
$h_{F, m} : K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F) \to H^2_{\mathrm{cont}}(G_F,
\mu_m^{\otimes 2})$ for $(m : F) \in F^\times$, establishes symbol identities and extension
functoriality, and proves Tate's multiplicative level-compatibility identity across $m \mid \ell$
under standard Lean axioms.

## Main declarations

- `Iwasawa.ProjectiveGaloisSymbol.KummerTensorSquare`,
  `Iwasawa.ProjectiveGaloisSymbol.tmul`,
  `Iwasawa.ProjectiveGaloisSymbol.kummerTensorPairing`,
  `Iwasawa.ProjectiveGaloisSymbol.kummerTensorSwap`,
  `Iwasawa.ProjectiveGaloisSymbol.kummerCupSymbol`.
- `Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod`,
  `Iwasawa.ProjectiveGaloisSymbol.galoisSymbol`,
  `Iwasawa.ProjectiveGaloisSymbol.ker_galoisSymbolUnmod_eq_iff_injective`,
  `Iwasawa.ProjectiveGaloisSymbol.explicitH2AddEquiv_galoisSymbolUnmod_symbol₂`,
  `Iwasawa.ProjectiveGaloisSymbol.kummerTensorSwap_galoisSymbolUnmod`,
  `Iwasawa.ProjectiveGaloisSymbol.galoisSymbol_prime_pow_neg_one_of_odd`.
- `Iwasawa.ProjectiveGaloisSymbol.kummerTensorBaseChange`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomBaseChange`,
  `Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod_baseChange`,
  `Iwasawa.ProjectiveGaloisSymbol.galoisSymbol_baseChange`,
  `Iwasawa.ProjectiveGaloisSymbol.kummerTensorMap`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomRes`,
  `Iwasawa.ProjectiveGaloisSymbol.galoisSymbolUnmod_res`,
  `Iwasawa.ProjectiveGaloisSymbol.galoisSymbol_res`.
- `Iwasawa.ProjectiveGaloisSymbol.kummerTensorPow`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomTransition`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomTransition_galoisSymbolUnmod`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomTransition_galoisSymbol`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomTransition_step_galoisSymbolUnmod`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomTransition_pow_le_galoisSymbolUnmod`,
  `Iwasawa.ProjectiveGaloisSymbol.cohomTransition_cohomBaseChange`.
-/

public section

open scoped Pointwise TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol

open MilnorKTheory TauCeti TauCeti.ContCohomology

/-! ### 1. The Discrete Galois Module $\mu_m^{\otimes 2}$ and Diagonal Continuous Action -/

/-- The Krull topology on $G_F = \mathrm{Gal}(F^{\mathrm{s}}/F)$ is compact and Hausdorff, hence
locally compact. -/
theorem locallyCompactSpace_absoluteGaloisGroup (F : Type*) [Field F] :
    LocallyCompactSpace (AbsoluteGaloisGroup F) :=
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

attribute [local instance] locallyCompactSpace_absoluteGaloisGroup

section CoefficientModule

variable (F : Type*) [Field F] (m : ℕ)

/-- The discrete continuous Galois module $\mu_m^{\otimes 2}$ over a field $F$, realized on the
tensor square `TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m)` with the diagonal
action of $G_F = \mathrm{Gal}(F^{\mathrm{s}}/F)$. -/
@[expose]
def KummerTensorSquare : Type _ :=
  TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m)

/-- Additive commutative group structure on `KummerTensorSquare F m`. -/
@[instance_reducible, expose]
noncomputable def instAddCommGroupKummerTensorSquare :
    AddCommGroup (KummerTensorSquare F m) :=
  inferInstanceAs
    (AddCommGroup (TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m)))

attribute [local instance] instAddCommGroupKummerTensorSquare

/-- $(\mathbb{Z}/m\mathbb{Z})$-module structure on `KummerTensorSquare F m`. -/
@[instance_reducible, expose]
noncomputable def instModuleZModKummerTensorSquare :
    Module (ZMod m) (KummerTensorSquare F m) :=
  inferInstanceAs
    (Module (ZMod m) (TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m)))

attribute [local instance] instModuleZModKummerTensorSquare

/-- Discrete topology on `KummerTensorSquare F m`. -/
@[instance_reducible, expose]
def instTopologicalSpaceKummerTensorSquare :
    TopologicalSpace (KummerTensorSquare F m) :=
  ⊥

attribute [local instance] instTopologicalSpaceKummerTensorSquare

/-- `KummerTensorSquare F m` carries the discrete topology. -/
theorem discreteTopology_kummerTensorSquare :
    DiscreteTopology (KummerTensorSquare F m) :=
  ⟨rfl⟩

attribute [local instance] discreteTopology_kummerTensorSquare

/-- Canonical $(\mathbb{Z}/m\mathbb{Z})$-linear equivalence identifying `KummerTensorSquare F m`
with `TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m)`. -/
@[expose]
noncomputable def equivTensorProduct :
    KummerTensorSquare F m ≃ₗ[ZMod m]
      TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m) :=
  LinearEquiv.refl (ZMod m) (TensorProduct (ZMod m) (KummerCoeff F m) (KummerCoeff F m))

/-- Pure tensor constructor $x \otimes y \in \mu_m^{\otimes 2}$ for
$x, y \in \mu_m(F^{\mathrm{s}})$. -/
@[expose]
noncomputable def tmul (x y : KummerCoeff F m) : KummerTensorSquare F m :=
  (equivTensorProduct F m).symm (x ⊗ₜ[ZMod m] y)

/-- Evaluating `equivTensorProduct F m` on `tmul F m x y` recovers $x \otimes y$. -/
@[simp, grind =]
theorem equivTensorProduct_tmul (x y : KummerCoeff F m) :
    equivTensorProduct F m (tmul F m x y) = x ⊗ₜ[ZMod m] y :=
  rfl

/-- Evaluating `(equivTensorProduct F m).symm` on $x \otimes y$ gives `tmul F m x y`. -/
@[simp, grind =]
theorem equivTensorProduct_symm_tmul (x y : KummerCoeff F m) :
    (equivTensorProduct F m).symm (x ⊗ₜ[ZMod m] y) = tmul F m x y :=
  rfl

/-- Left additivity of pure tensors in `KummerTensorSquare F m`. -/
@[simp, grind =]
theorem add_tmul_kummer (x₁ x₂ y : KummerCoeff F m) :
    tmul F m (x₁ + x₂) y = tmul F m x₁ y + tmul F m x₂ y :=
  TensorProduct.add_tmul x₁ x₂ y

/-- Right additivity of pure tensors in `KummerTensorSquare F m`. -/
@[simp, grind =]
theorem tmul_add_kummer (x y₁ y₂ : KummerCoeff F m) :
    tmul F m x (y₁ + y₂) = tmul F m x y₁ + tmul F m x y₂ :=
  TensorProduct.tmul_add x y₁ y₂

/-- Left zero law for pure tensors in `KummerTensorSquare F m`. -/
@[simp, grind =]
theorem zero_tmul_kummer (y : KummerCoeff F m) :
    tmul F m 0 y = 0 :=
  TensorProduct.zero_tmul (KummerCoeff F m) y

/-- Right zero law for pure tensors in `KummerTensorSquare F m`. -/
@[simp, grind =]
theorem tmul_zero_kummer (x : KummerCoeff F m) :
    tmul F m x 0 = 0 :=
  TensorProduct.tmul_zero (KummerCoeff F m) x

/-- Left scalar law $(r \cdot x) \otimes y = r \cdot (x \otimes y)$ over `ZMod m`. -/
@[simp]
theorem smul_tmul_left_zmod (r : ZMod m) (x y : KummerCoeff F m) :
    tmul F m (r • x) y = r • tmul F m x y :=
  TensorProduct.smul_tmul' r x y

/-- Right scalar law $x \otimes (r \cdot y) = r \cdot (x \otimes y)$ over `ZMod m`. -/
@[simp]
theorem tmul_smul_right_zmod (r : ZMod m) (x y : KummerCoeff F m) :
    tmul F m x (r • y) = r • tmul F m x y :=
  TensorProduct.tmul_smul r x y

/-- Every element of `KummerTensorSquare F m` is annihilated by $m$. -/
@[simp]
theorem nsmul_kummerTensorSquare_eq_zero (z : KummerTensorSquare F m) : m • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m) m z, CharP.cast_eq_zero (ZMod m) m, zero_smul]

/-- $(\mathbb{Z}/m\mathbb{Z})$-linear action of $g \in G_F$ on `KummerCoeff F m`. -/
@[expose]
noncomputable def kummerSmulLinear (g : AbsoluteGaloisGroup F) :
    KummerCoeff F m →ₗ[ZMod m] KummerCoeff F m :=
  (AddMonoidHom.mk' (fun x : KummerCoeff F m ↦ g • x) (smul_add g)).toZModLinearMap m

/-- Pointwise evaluation of `kummerSmulLinear F m g`. -/
@[simp]
theorem kummerSmulLinear_apply (g : AbsoluteGaloisGroup F) (x : KummerCoeff F m) :
    kummerSmulLinear F m g x = g • x :=
  rfl

private theorem kummerSmulLinear_one :
    kummerSmulLinear F m 1 = LinearMap.id :=
  LinearMap.ext fun x ↦ one_smul (AbsoluteGaloisGroup F) x

private theorem kummerSmulLinear_mul (g h : AbsoluteGaloisGroup F) :
    kummerSmulLinear F m (g * h) = (kummerSmulLinear F m g).comp (kummerSmulLinear F m h) :=
  LinearMap.ext fun x ↦ mul_smul g h x

/-- Diagonal $(\mathbb{Z}/m\mathbb{Z})$-linear action of $g \in G_F$ on
`KummerTensorSquare F m`. -/
@[expose]
noncomputable def kummerTensorLinearEnd (g : AbsoluteGaloisGroup F) :
    KummerTensorSquare F m →ₗ[ZMod m] KummerTensorSquare F m :=
  (equivTensorProduct F m).symm.toLinearMap.comp
    ((TensorProduct.map (kummerSmulLinear F m g) (kummerSmulLinear F m g)).comp
      (equivTensorProduct F m).toLinearMap)

/-- Diagonal distributive action of $G_F = \mathrm{Gal}(F^{\mathrm{s}}/F)$ on
`KummerTensorSquare F m`. -/
@[instance_reducible, expose]
noncomputable def instDistribMulActionKummerTensorSquare :
    DistribMulAction (AbsoluteGaloisGroup F) (KummerTensorSquare F m) where
  smul g z := kummerTensorLinearEnd F m g z
  one_smul z := by
    change kummerTensorLinearEnd F m 1 z = z
    simp [kummerTensorLinearEnd, kummerSmulLinear_one]
  mul_smul g h z := by
    change kummerTensorLinearEnd F m (g * h) z =
      kummerTensorLinearEnd F m g (kummerTensorLinearEnd F m h z)
    simp [kummerTensorLinearEnd, kummerSmulLinear_mul, TensorProduct.map_comp]
  smul_zero g := map_zero (kummerTensorLinearEnd F m g)
  smul_add g y z := map_add (kummerTensorLinearEnd F m g) y z

attribute [local instance] instDistribMulActionKummerTensorSquare

/-- Diagonal Galois action on pure tensors: $g \cdot (x \otimes y) = (g \cdot x) \otimes
(g \cdot y)$. -/
@[simp, grind =]
theorem smul_tmul (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m) :
    g • tmul F m x y = tmul F m (g • x) (g • y) := by
  change (equivTensorProduct F m).symm
    (TensorProduct.map (kummerSmulLinear F m g) (kummerSmulLinear F m g)
      (equivTensorProduct F m (tmul F m x y))) = tmul F m (g • x) (g • y)
  rw [equivTensorProduct_tmul, TensorProduct.map_tmul, kummerSmulLinear_apply,
    kummerSmulLinear_apply, equivTensorProduct_symm_tmul]

/-- Commutativity of `ZMod m`-scalars with the diagonal $G_F$-action on
`KummerTensorSquare F m`. -/
theorem smulCommClass_zmod_galois_kummerTensorSquare :
    SMulCommClass (ZMod m) (AbsoluteGaloisGroup F) (KummerTensorSquare F m) where
  smul_comm r g z := by
    change r • kummerTensorLinearEnd F m g z = kummerTensorLinearEnd F m g (r • z)
    exact (map_smul (kummerTensorLinearEnd F m g) r z).symm

attribute [local instance] smulCommClass_zmod_galois_kummerTensorSquare

/-- Induction principle on `KummerTensorSquare F m` from pure tensors `tmul F m x y` and sums. -/
@[elab_as_elim]
theorem inductionOn {motive : KummerTensorSquare F m → Prop} (z : KummerTensorSquare F m)
    (htmul : ∀ x y : KummerCoeff F m, motive (tmul F m x y))
    (hadd : ∀ a b : KummerTensorSquare F m, motive a → motive b → motive (a + b)) :
    motive z := by
  rw [← (equivTensorProduct F m).symm_apply_apply z]
  exact TensorProduct.inductionOn
    (motive := fun w ↦ motive ((equivTensorProduct F m).symm w))
    (equivTensorProduct F m z) htmul fun a b ha hb ↦ by
      rw [map_add]
      exact hadd _ _ ha hb

/-- Two additive homomorphisms out of `KummerTensorSquare F m` coincide iff they agree on every
pure tensor `tmul F m x y`. -/
@[ext]
theorem addMonoidHom_ext {B : Type*} [AddCommGroup B]
    {f₁ f₂ : KummerTensorSquare F m →+ B}
    (h : ∀ x y : KummerCoeff F m, f₁ (tmul F m x y) = f₂ (tmul F m x y)) : f₁ = f₂ := by
  ext z
  refine inductionOn F m (motive := fun z ↦ f₁ z = f₂ z) z h fun a b ha hb ↦ ?_
  rw [map_add, map_add, ha, hb]

/-- The diagonal action of $G_F$ on `KummerTensorSquare F m` is continuous for the Krull topology
on $G_F$ and the discrete topology on `KummerTensorSquare F m`. -/
theorem continuousSMul_kummerTensorSquare :
    ContinuousSMul (AbsoluteGaloisGroup F) (KummerTensorSquare F m) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro z
  refine inductionOn F m
    (motive := fun z ↦ IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) z :
      Set (AbsoluteGaloisGroup F)))
    z (fun x y ↦ ?_) fun a b ha hb ↦ ?_
  · have hx : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) x :
        Set (AbsoluteGaloisGroup F)) :=
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) x
    have hy : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) y :
        Set (AbsoluteGaloisGroup F)) :=
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) y
    refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) x ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) y) (fun g hg ↦ ?_) (hx.inter hy)
    rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hg
    rw [MulAction.mem_stabilizer_iff, smul_tmul, hg.1, hg.2]
  · refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) a ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) b) (fun g hg ↦ ?_) (ha.inter hb)
    rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hg
    rw [MulAction.mem_stabilizer_iff, smul_add, hg.1, hg.2]

attribute [local instance] continuousSMul_kummerTensorSquare

/-- The canonical bi-additive tensor pairing
$\beta_{F, m} : \mu_m \to_+ \mu_m \to_+ \mu_m^{\otimes 2}$ sending $(x, y) \mapsto x \otimes y$. -/
@[expose]
noncomputable def kummerTensorPairing :
    KummerCoeff F m →+ KummerCoeff F m →+ KummerTensorSquare F m :=
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ tmul F m x y) (tmul_add_kummer F m x))
    fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ add_tmul_kummer F m x₁ x₂ y

/-- Pointwise evaluation of `kummerTensorPairing F m` on $(x, y)$ gives `tmul F m x y`. -/
@[simp, grind =]
theorem kummerTensorPairing_apply (x y : KummerCoeff F m) :
    kummerTensorPairing F m x y = tmul F m x y :=
  rfl

/-- $G_F$-equivariance of `kummerTensorPairing F m`: $\beta_{F, m}(g \cdot x, g \cdot y) =
g \cdot \beta_{F, m}(x, y)$. -/
theorem kummerTensorPairing_smul (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F m) :
    kummerTensorPairing F m (g • x) (g • y) = g • kummerTensorPairing F m x y :=
  (smul_tmul F m g x y).symm

/-- Underlying $(\mathbb{Z}/m\mathbb{Z})$-linear involution swapping tensor factors on
`KummerTensorSquare F m`. -/
@[expose]
noncomputable def kummerTensorSwapLinear :
    KummerTensorSquare F m ≃ₗ[ZMod m] KummerTensorSquare F m :=
  (equivTensorProduct F m).trans
    ((TensorProduct.comm (ZMod m) (KummerCoeff F m) (KummerCoeff F m)).trans
      (equivTensorProduct F m).symm)

/-- Action of `kummerTensorSwapLinear F m` on pure tensors. -/
@[simp, grind =]
theorem kummerTensorSwapLinear_tmul (x y : KummerCoeff F m) :
    kummerTensorSwapLinear F m (tmul F m x y) = tmul F m y x := by
  simp [kummerTensorSwapLinear]

/-- The $G_F$-equivariant factor-swap homomorphism $\tau_{\mathrm{swap}} : \mu_m^{\otimes 2} \to
\mu_m^{\otimes 2}$ sending $x \otimes y \mapsto y \otimes x$. -/
@[expose]
noncomputable def kummerTensorSwap :
    KummerTensorSquare F m →+[AbsoluteGaloisGroup F] KummerTensorSquare F m where
  toFun := kummerTensorSwapLinear F m
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' g z := by
    refine inductionOn F m
      (motive := fun z ↦ kummerTensorSwapLinear F m (g • z) =
        g • kummerTensorSwapLinear F m z)
      z (fun x y ↦ ?_) fun a b ha hb ↦ ?_
    · rw [smul_tmul, kummerTensorSwapLinear_tmul, kummerTensorSwapLinear_tmul, smul_tmul]
    · rw [smul_add, map_add, map_add, smul_add, ha, hb]

/-- Action of `kummerTensorSwap F m` on a pure tensor: $\tau_{\mathrm{swap}}(x \otimes y) =
y \otimes x$. -/
@[simp, grind =]
theorem kummerTensorSwap_tmul (x y : KummerCoeff F m) :
    kummerTensorSwap F m (tmul F m x y) = tmul F m y x :=
  kummerTensorSwapLinear_tmul F m x y

/-- `kummerTensorSwap F m` is an involution:
$\tau_{\mathrm{swap}}(\tau_{\mathrm{swap}}(z)) = z$. -/
@[simp]
theorem kummerTensorSwap_involutive (z : KummerTensorSquare F m) :
    kummerTensorSwap F m (kummerTensorSwap F m z) = z := by
  refine inductionOn F m
    (motive := fun z ↦ kummerTensorSwap F m (kummerTensorSwap F m z) = z)
    z (fun x y ↦ by rw [kummerTensorSwap_tmul, kummerTensorSwap_tmul]) fun a b ha hb ↦ ?_
  rw [map_add, map_add, ha, hb]

/-- Every continuous cohomology class in $H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$ is
annihilated by $m$. -/
@[simp]
theorem nsmul_cohom_kummerTensorSquare_eq_zero
    (c : H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)) : m • c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_nsmul]
    have hz : m • z = 0 := by
      refine Subtype.ext (funext fun q ↦ ?_)
      change m • (z : AbsoluteGaloisGroup F × AbsoluteGaloisGroup F →
        KummerTensorSquare F m) q = 0
      exact nsmul_kummerTensorSquare_eq_zero F m _
    rw [hz, QuotientAddGroup.mk_zero]

/-- Integer scalar form $(m : \mathbb{Z}) \cdot c = 0$ on
$H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$. -/
theorem zsmul_cohom_kummerTensorSquare_eq_zero
    (c : H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)) : (m : ℤ) • c = 0 := by
  rw [natCast_zsmul]
  exact nsmul_cohom_kummerTensorSquare_eq_zero F m c

/-- Canonical $(\mathbb{Z}/m\mathbb{Z})$-module structure on
$H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$. -/
@[instance_reducible, expose]
noncomputable def instModuleZModCohomKummerTensorSquare :
    Module (ZMod m) (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)) :=
  AddCommGroup.zmodModule (nsmul_cohom_kummerTensorSquare_eq_zero F m)

attribute [local instance] instModuleZModCohomKummerTensorSquare

end CoefficientModule

attribute [local instance]
  instAddCommGroupKummerTensorSquare
  instModuleZModKummerTensorSquare
  instTopologicalSpaceKummerTensorSquare
  discreteTopology_kummerTensorSquare
  instDistribMulActionKummerTensorSquare
  smulCommClass_zmod_galois_kummerTensorSquare
  continuousSMul_kummerTensorSquare
  instModuleZModCohomKummerTensorSquare

/-! ### 2. Mod-$m$ Galois–Tate Symbol from Steinberg's Relation and Key Symbol Identities -/

section ModMGaloisSymbol

variable (F : Type*) [Field F] (m : ℕ)

/-- The mod-$m$ Kummer cup symbol $(a, b)_{F, m} = \kappa_m(a) \smile \kappa_m(b) \in
H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$ for $(m : F) \in F^\times$ and $a, b \in F^\times$. -/
@[expose]
noncomputable def kummerCupSymbol (hm : IsUnit (m : F)) (a b : Fˣ) :
    H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) :=
  explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
    (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology
    (kummerTensorPairing_smul F m) (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd

/-- Unfolding equation for `kummerCupSymbol`. -/
theorem kummerCupSymbol_def (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCupSymbol F m hm a b =
      explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology
        (kummerTensorPairing_smul F m) (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd :=
  rfl

variable {F m}

/-- Left multiplicativity-to-additivity of the Kummer cup symbol:
$(a_1 a_2, b)_{F, m} = (a_1, b)_{F, m} + (a_2, b)_{F, m}$. -/
@[simp, grind =]
theorem kummerCupSymbol_mul_left (hm : IsUnit (m : F)) (a₁ a₂ b : Fˣ) :
    kummerCupSymbol F m hm (a₁ * a₂) b =
      kummerCupSymbol F m hm a₁ b + kummerCupSymbol F m hm a₂ b := by
  simp [kummerCupSymbol_def]

/-- Right multiplicativity-to-additivity of the Kummer cup symbol:
$(a, b_1 b_2)_{F, m} = (a, b_1)_{F, m} + (a, b_2)_{F, m}$. -/
@[simp, grind =]
theorem kummerCupSymbol_mul_right (hm : IsUnit (m : F)) (a b₁ b₂ : Fˣ) :
    kummerCupSymbol F m hm a (b₁ * b₂) =
      kummerCupSymbol F m hm a b₁ + kummerCupSymbol F m hm a b₂ := by
  simp [kummerCupSymbol_def]

/-- Left identity law $(1, b)_{F, m} = 0$. -/
@[simp]
theorem kummerCupSymbol_one_left (hm : IsUnit (m : F)) (b : Fˣ) :
    kummerCupSymbol F m hm 1 b = 0 := by
  simp [kummerCupSymbol_def]

/-- Right identity law $(a, 1)_{F, m} = 0$. -/
@[simp]
theorem kummerCupSymbol_one_right (hm : IsUnit (m : F)) (a : Fˣ) :
    kummerCupSymbol F m hm a 1 = 0 := by
  simp [kummerCupSymbol_def]

/-- Left $m$-th power annihilation $(a^m, b)_{F, m} = 0$. -/
@[simp]
theorem kummerCupSymbol_pow_self_left (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCupSymbol F m hm (a ^ m) b = 0 := by
  have hk : kummerMap F m hm (a ^ m) = 1 := (kummerMap_eq_one_iff hm (a ^ m)).mpr ⟨a, rfl⟩
  simp [kummerCupSymbol_def, hk]

/-- Right $m$-th power annihilation $(a, b^m)_{F, m} = 0$. -/
@[simp]
theorem kummerCupSymbol_pow_self_right (hm : IsUnit (m : F)) (a b : Fˣ) :
    kummerCupSymbol F m hm a (b ^ m) = 0 := by
  have hk : kummerMap F m hm (b ^ m) = 1 := (kummerMap_eq_one_iff hm (b ^ m)).mpr ⟨b, rfl⟩
  simp [kummerCupSymbol_def, hk]

/-- **Tate's Steinberg relation for the Kummer cup symbol**: $(a, b)_{F, m} = 0$ whenever
$(a : F) + (b : F) = 1$. -/
theorem kummerCupSymbol_eq_zero_of_add_eq_one (hm : IsUnit (m : F)) {a b : Fˣ}
    (hab : (a : F) + (b : F) = 1) :
    kummerCupSymbol F m hm a b = 0 :=
  explicitCup11_kummerMap_eq_zero_of_add_eq_one (kummerTensorPairing F m)
    (kummerTensorPairing_smul F m) hm hab

/-- Written multiplicatively, $(a, b) \mapsto (a, b)_{F, m}$ is a Steinberg symbol on $F$. -/
theorem isSteinbergSymbol_ofAdd_kummerCupSymbol (hm : IsUnit (m : F)) :
    IsSteinbergSymbol (fun a b : Fˣ ↦ Multiplicative.ofAdd (kummerCupSymbol F m hm a b)) := by
  rw [isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ by rw [kummerCupSymbol_mul_left, ofAdd_add],
    fun a b₁ b₂ ↦ by rw [kummerCupSymbol_mul_right, ofAdd_add], fun a h ↦ ?_⟩
  rw [kummerCupSymbol_eq_zero_of_add_eq_one hm (by simp), ofAdd_zero]

variable (F m)

/-- **The unmodded Galois–Tate symbol**
$h^{\mathrm{unmod}}_{F, m} : K_2^{\mathrm{M}}(F) \to H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$
for $(m : F) \in F^\times$, descended from `kummerCupSymbol F m hm` via
`MilnorKTheory.steinbergSymbolAddEquiv`. -/
@[expose]
noncomputable def galoisSymbolUnmod (hm : IsUnit (m : F)) :
    MilnorKGroup F 2 →+ H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) :=
  (steinbergSymbolAddEquiv F (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m))).symm
    ⟨fun a b ↦ Multiplicative.ofAdd (kummerCupSymbol F m hm a b),
      isSteinbergSymbol_ofAdd_kummerCupSymbol hm⟩

/-- Unfolding equation for `galoisSymbolUnmod`. -/
theorem galoisSymbolUnmod_def (hm : IsUnit (m : F)) :
    galoisSymbolUnmod F m hm =
      (steinbergSymbolAddEquiv F (H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m))).symm
        ⟨fun a b ↦ Multiplicative.ofAdd (kummerCupSymbol F m hm a b),
          isSteinbergSymbol_ofAdd_kummerCupSymbol hm⟩ :=
  rfl

variable {F m}

/-- Evaluation of `galoisSymbolUnmod F m hm` on a Milnor symbol $\{a, b\} \in K_2^{\mathrm{M}}(F)$
recovers $\kappa_m(a) \smile \kappa_m(b)$. -/
@[simp, grind =]
theorem galoisSymbolUnmod_symbol₂ (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbolUnmod F m hm (symbol₂ a b) = kummerCupSymbol F m hm a b := by
  rw [galoisSymbolUnmod_def, steinbergSymbolAddEquiv_symm_apply_symbol₂, toAdd_ofAdd]

/-- Uniqueness of `galoisSymbolUnmod`: any additive homomorphism out of $K_2^{\mathrm{M}}(F)$
sending every $\{a, b\}$ to $\kappa_m(a) \smile \kappa_m(b)$ equals `galoisSymbolUnmod F m hm`. -/
theorem galoisSymbolUnmod_unique (hm : IsUnit (m : F))
    {φ : MilnorKGroup F 2 →+ H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)}
    (hφ : ∀ a b : Fˣ, φ (symbol₂ a b) = kummerCupSymbol F m hm a b) :
    φ = galoisSymbolUnmod F m hm :=
  hom_ext_symbol₂ fun a b ↦ (hφ a b).trans (galoisSymbolUnmod_symbol₂ hm a b).symm

/-- `galoisSymbolUnmod F m hm` vanishes on $m \cdot K_2^{\mathrm{M}}(F)$. -/
theorem smul_top_le_ker_galoisSymbolUnmod (hm : IsUnit (m : F)) :
    (m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)) ≤
      LinearMap.ker (galoisSymbolUnmod F m hm).toIntLinearMap := by
  rintro _ ⟨x, -, rfl⟩
  rw [DistribSMul.toLinearMap_apply, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, map_zsmul]
  exact zsmul_cohom_kummerTensorSquare_eq_zero F m _

variable (F m)

/-- **The mod-$m$ Galois–Tate symbol**
$h_{F, m} : K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F) \to H^2_{\mathrm{cont}}(G_F,
\mu_m^{\otimes 2})$ for $(m : F) \in F^\times$. -/
@[expose]
noncomputable def galoisSymbol (hm : IsUnit (m : F)) :
    QuotSMulTop (m : ℤ) (MilnorKGroup F 2) →+
      H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) :=
  (Submodule.liftQ ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))
    (galoisSymbolUnmod F m hm).toIntLinearMap
    (smul_top_le_ker_galoisSymbolUnmod hm)).toAddMonoidHom

/-- Unfolding equation for `galoisSymbol`. -/
theorem galoisSymbol_def (hm : IsUnit (m : F)) :
    galoisSymbol F m hm =
      (Submodule.liftQ ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))
        (galoisSymbolUnmod F m hm).toIntLinearMap
        (smul_top_le_ker_galoisSymbolUnmod hm)).toAddMonoidHom :=
  rfl

variable {F m}

/-- Evaluation of `galoisSymbol F m hm` on a quotient class $\bar{x}$ equals
`galoisSymbolUnmod F m hm x`. -/
@[simp, grind =]
theorem galoisSymbol_mk (hm : IsUnit (m : F)) (x : MilnorKGroup F 2) :
    galoisSymbol F m hm (Submodule.Quotient.mk x) = galoisSymbolUnmod F m hm x :=
  rfl

/-- Evaluation of `galoisSymbol F m hm` on $\overline{\{a, b\}}$ recovers
$\kappa_m(a) \smile \kappa_m(b)$. -/
theorem galoisSymbol_mk_symbol₂ (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a b)) = kummerCupSymbol F m hm a b :=
  galoisSymbolUnmod_symbol₂ hm a b

/-- Uniqueness of `galoisSymbol F m hm` on $K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$. -/
theorem galoisSymbol_unique (hm : IsUnit (m : F))
    {ψ : QuotSMulTop (m : ℤ) (MilnorKGroup F 2) →+
      H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)}
    (hψ : ∀ a b : Fˣ, ψ (Submodule.Quotient.mk (symbol₂ a b)) = kummerCupSymbol F m hm a b) :
    ψ = galoisSymbol F m hm := by
  have hcomp : ψ.comp ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2))).mkQ.toAddMonoidHom =
      galoisSymbolUnmod F m hm :=
    galoisSymbolUnmod_unique hm hψ
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact DFunLike.congr_fun hcomp x

/-- Injectivity of `galoisSymbol F m hm` holds iff the kernel of `galoisSymbolUnmod F m hm` is
precisely $m \cdot K_2^{\mathrm{M}}(F)$. -/
theorem ker_galoisSymbolUnmod_eq_iff_injective (hm : IsUnit (m : F)) :
    LinearMap.ker (galoisSymbolUnmod F m hm).toIntLinearMap =
        (m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)) ↔
      Function.Injective (galoisSymbol F m hm) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  refine ⟨fun h ↦ (AddSubgroup.eq_bot_iff_forall _).mpr fun q hq ↦ ?_,
    fun h ↦ le_antisymm (fun x hx ↦ ?_) (smul_top_le_ker_galoisSymbolUnmod hm)⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hx : x ∈ LinearMap.ker (galoisSymbolUnmod F m hm).toIntLinearMap := hq
    rw [h] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  · rw [← Submodule.Quotient.mk_eq_zero]
    have hq : Submodule.Quotient.mk x ∈ (galoisSymbol F m hm).ker := hx
    rw [h] at hq
    exact hq

/-- **Comparison with canonical categorical continuous cohomology**: under
`explicitH2AddEquivContinuousCohomology`, `galoisSymbolUnmod F m hm (symbol₂ a b)` corresponds to
the Alexander–Whitney $(1, 1)$ cup product of `kummerMapCanonical F m hm a` and
`kummerMapCanonical F m hm b`. -/
theorem explicitH2AddEquiv_galoisSymbolUnmod_symbol₂ (hm : IsUnit (m : F)) (a b : Fˣ) :
    explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerTensorSquare F m)
        (galoisSymbolUnmod F m hm (symbol₂ a b)) =
      (ofDiscreteModulePairing (kummerTensorPairing F m) (kummerTensorPairing_smul F m)).cup 1 1
        (kummerMapCanonical F m hm a).toAdd (kummerMapCanonical F m hm b).toAdd := by
  rw [galoisSymbolUnmod_symbol₂, kummerCupSymbol_def, explicitIso_kummerMap, explicitIso_kummerMap,
    explicitAddEquiv_cup11]

/-- Anti-diagonal identity $h^{\mathrm{unmod}}_{F, m}(\{a, -a\}) = 0$. -/
theorem galoisSymbolUnmod_neg_self (hm : IsUnit (m : F)) (a : Fˣ) :
    galoisSymbolUnmod F m hm (symbol₂ a (-a)) = 0 := by
  rw [symbol₂_neg_self, map_zero]

/-- Mod-$m$ anti-diagonal identity $h_{F, m}(\overline{\{a, -a\}}) = 0$. -/
theorem galoisSymbol_neg_self (hm : IsUnit (m : F)) (a : Fˣ) :
    galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a (-a))) = 0 := by
  rw [galoisSymbol_mk, galoisSymbolUnmod_neg_self]

/-- Skew-symmetry
$h^{\mathrm{unmod}}_{F, m}(\{a, b\}) + h^{\mathrm{unmod}}_{F, m}(\{b, a\}) = 0$. -/
theorem galoisSymbolUnmod_symm_add (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbolUnmod F m hm (symbol₂ a b) + galoisSymbolUnmod F m hm (symbol₂ b a) = 0 := by
  rw [← map_add, symbol₂_symm a b, neg_add_cancel, map_zero]

/-- Mod-$m$ skew-symmetry $h_{F, m}(\overline{\{a, b\}}) + h_{F, m}(\overline{\{b, a\}}) = 0$. -/
theorem galoisSymbol_symm_add (hm : IsUnit (m : F)) (a b : Fˣ) :
    galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a b)) +
      galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ b a)) = 0 := by
  rw [galoisSymbol_mk, galoisSymbol_mk, galoisSymbolUnmod_symm_add]

/-- **Factor-swap invariance of the Galois symbol**: pushing forward along the tensor factor-swap
involution $x \otimes y \mapsto y \otimes x$ fixes every class $h^{\mathrm{unmod}}_{F, m}(x)$,
because graded anti-commutativity of the $(1, 1)$ cup product cancels skew-symmetry of Milnor
symbols. -/
theorem kummerTensorSwap_galoisSymbolUnmod (hm : IsUnit (m : F)) (x : MilnorKGroup F 2) :
    explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) (kummerTensorSwap F m)
        continuous_of_discreteTopology (galoisSymbolUnmod F m hm x) =
      galoisSymbolUnmod F m hm x := by
  let lhs : MilnorKGroup F 2 →+ H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) :=
    (explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) (kummerTensorSwap F m)
      continuous_of_discreteTopology).comp (galoisSymbolUnmod F m hm)
  suffices lhs = galoisSymbolUnmod F m hm from DFunLike.congr_fun this x
  refine hom_ext_symbol₂ fun a b ↦ ?_
  let hflip_cont := (kummerTensorPairing F m).continuous_flip continuous_of_discreteTopology
  let hflip_eq := (kummerTensorPairing F m).flip_map_smul (kummerTensorPairing_smul F m)
  have hstep := explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m)
    (KummerCoeff F m) (KummerTensorSquare F m) (KummerCoeff F m) (KummerCoeff F m)
    (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology
    (kummerTensorPairing_smul F m) (kummerTensorPairing F m).flip hflip_cont hflip_eq
    (DistribMulActionHom.id _) (DistribMulActionHom.id _) (kummerTensorSwap F m)
    continuous_id continuous_id continuous_of_discreteTopology
    (fun u v ↦ kummerTensorSwap_tmul F m u v)
    (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd
  rw [explicitCoeff1_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply] at hstep
  have hlhs : lhs (symbol₂ a b) =
      explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (KummerTensorSquare F m) (kummerTensorPairing F m).flip hflip_cont
        hflip_eq (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd :=
    (congrArg (explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m)
      (kummerTensorSwap F m) continuous_of_discreteTopology)
      (galoisSymbolUnmod_symbol₂ hm a b)).trans hstep
  have hanti := explicitCup11_eq_neg_flip (AbsoluteGaloisGroup F) (KummerCoeff F m)
    (KummerCoeff F m) (KummerTensorSquare F m) (kummerTensorPairing F m)
    continuous_of_discreteTopology (kummerTensorPairing_smul F m)
    (kummerMap F m hm b).toAdd (kummerMap F m hm a).toAdd
  have hrhs : galoisSymbolUnmod F m hm (symbol₂ a b) =
      explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
        (KummerTensorSquare F m) (kummerTensorPairing F m).flip hflip_cont
        hflip_eq (kummerMap F m hm a).toAdd (kummerMap F m hm b).toAdd :=
    (congrArg (galoisSymbolUnmod F m hm) (symbol₂_symm a b)).trans <|
      (map_neg (galoisSymbolUnmod F m hm) (symbol₂ b a)).trans <|
        (congrArg Neg.neg (galoisSymbolUnmod_symbol₂ hm b a)).trans <|
          (congrArg Neg.neg hanti).trans (neg_neg _)
  exact hlhs.trans hrhs.symm

/-- Diagonal identity $h^{\mathrm{unmod}}_{F, m}(\{a, a\}) = h^{\mathrm{unmod}}_{F, m}(\{a, -1\})
= \kappa_m(a) \smile \kappa_m(-1)$. -/
theorem galoisSymbolUnmod_self_eq_neg_one (hm : IsUnit (m : F)) (a : Fˣ) :
    galoisSymbolUnmod F m hm (symbol₂ a a) = kummerCupSymbol F m hm a (-1) ∧
      galoisSymbolUnmod F m hm (symbol₂ a (-1)) = kummerCupSymbol F m hm a (-1) := by
  rw [symbol₂_self_eq_neg_one, galoisSymbolUnmod_symbol₂]
  exact ⟨rfl, rfl⟩

/-- Mod-$m$ diagonal identity $h_{F, m}(\overline{\{a, a\}}) = h_{F, m}(\overline{\{a, -1\}}) =
\kappa_m(a) \smile \kappa_m(-1)$. -/
theorem galoisSymbol_self_eq_neg_one (hm : IsUnit (m : F)) (a : Fˣ) :
    galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a a)) = kummerCupSymbol F m hm a (-1) ∧
      galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a (-1))) =
        kummerCupSymbol F m hm a (-1) := by
  rw [galoisSymbol_mk, galoisSymbol_mk]
  exact galoisSymbolUnmod_self_eq_neg_one hm a

/-- When $m$ is odd, $\kappa_m(-1) = 0$ and both $h^{\mathrm{unmod}}_{F, m}(\{a, -1\}) = 0$ and
$h^{\mathrm{unmod}}_{F, m}(\{a, a\}) = 0$. -/
theorem galoisSymbolUnmod_neg_one_of_odd (hm : IsUnit (m : F)) (hodd : Odd m) (a : Fˣ) :
    (kummerMap F m hm (-1 : Fˣ)).toAdd = 0 ∧
      galoisSymbolUnmod F m hm (symbol₂ a (-1)) = 0 ∧
      galoisSymbolUnmod F m hm (symbol₂ a a) = 0 := by
  have hk : kummerMap F m hm (-1 : Fˣ) = 1 :=
    (kummerMap_eq_one_iff hm (-1 : Fˣ)).mpr ⟨-1, hodd.neg_one_pow⟩
  have hk0 : (kummerMap F m hm (-1 : Fˣ)).toAdd = 0 := by rw [hk, toAdd_one]
  have hcup : kummerCupSymbol F m hm a (-1) = 0 := by
    rw [kummerCupSymbol_def, hk0, map_zero]
  rw [symbol₂_self_eq_neg_one, galoisSymbolUnmod_symbol₂, hcup]
  exact ⟨hk0, rfl, rfl⟩

/-- When $m$ is odd, $h_{F, m}(\overline{\{a, -1\}}) = 0$ and
$h_{F, m}(\overline{\{a, a\}}) = 0$. -/
theorem galoisSymbol_neg_one_of_odd (hm : IsUnit (m : F)) (hodd : Odd m) (a : Fˣ) :
    galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a (-1))) = 0 ∧
      galoisSymbol F m hm (Submodule.Quotient.mk (symbol₂ a a)) = 0 := by
  have h := galoisSymbolUnmod_neg_one_of_odd hm hodd a
  rw [galoisSymbol_mk, galoisSymbol_mk, h.2.1, h.2.2]
  exact ⟨rfl, rfl⟩

/-- For any odd prime $p$ invertible in $F$ and any $n \in \mathbb{N}$,
$h_{F, p^n}(\overline{\{a, -1\}}) = 0$ and $h_{F, p^n}(\overline{\{a, a\}}) = 0$. -/
theorem galoisSymbol_prime_pow_neg_one_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hunit : IsUnit (p : F)) (n : ℕ) (a : Fˣ) :
    galoisSymbol F (p ^ n) (by simpa using hunit.pow n)
        (Submodule.Quotient.mk (symbol₂ a (-1))) = 0 ∧
      galoisSymbol F (p ^ n) (by simpa using hunit.pow n)
        (Submodule.Quotient.mk (symbol₂ a a)) = 0 :=
  galoisSymbol_neg_one_of_odd (by simpa using hunit.pow n) ((hp.odd_of_ne_two hp2).pow) a

end ModMGaloisSymbol

/-! ### 3. Functoriality of the Mod-$m$ Galois Symbol Along Field Extensions -/

section ExtensionFunctoriality

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L] (m : ℕ)

/-- Coefficient base-change map $\mu_m(F^{\mathrm{s}})^{\otimes 2} \to
\mu_m(L^{\mathrm{s}})^{\otimes 2}$ along an $F$-embedding of separable closures
$\tau : F^{\mathrm{s}} \to_F L^{\mathrm{s}}$. -/
@[expose]
noncomputable def kummerTensorBaseChange (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    KummerTensorSquare F m →+ KummerTensorSquare L m :=
  ((equivTensorProduct L m).symm.toLinearMap.comp
    ((TensorProduct.map ((kummerCoeffBaseChange m τ).toZModLinearMap m)
      ((kummerCoeffBaseChange m τ).toZModLinearMap m)).comp
      (equivTensorProduct F m).toLinearMap)).toAddMonoidHom

/-- Action of `kummerTensorBaseChange m τ` on a pure tensor. -/
@[simp, grind =]
theorem kummerTensorBaseChange_tmul (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (x y : KummerCoeff F m) :
    kummerTensorBaseChange m τ (tmul F m x y) =
      tmul L m (kummerCoeffBaseChange m τ x) (kummerCoeffBaseChange m τ y) :=
  rfl

/-- Equivariance of `kummerTensorBaseChange m τ` along `absoluteGaloisGroupMap τ`. -/
theorem kummerTensorBaseChange_smul (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (g : AbsoluteGaloisGroup L) (z : KummerTensorSquare F m) :
    kummerTensorBaseChange m τ (absoluteGaloisGroupMap τ g • z) =
      g • kummerTensorBaseChange m τ z := by
  refine inductionOn F m
    (motive := fun z ↦ kummerTensorBaseChange m τ (absoluteGaloisGroupMap τ g • z) =
      g • kummerTensorBaseChange m τ z)
    z (fun x y ↦ ?_) fun a b ha hb ↦ ?_
  · simp only [smul_tmul, kummerTensorBaseChange_tmul, kummerCoeffBaseChange_smul]
  · rw [smul_add, map_add, map_add, smul_add, ha, hb]

/-- Cohomological pullback $\mathrm{res}_\tau : H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2}) \to
H^2_{\mathrm{cont}}(G_L, \mu_m^{\otimes 2})$ along $\tau : F^{\mathrm{s}} \to_F L^{\mathrm{s}}$. -/
@[expose]
noncomputable def cohomBaseChange (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) →+
      H2 (AbsoluteGaloisGroup L) (KummerTensorSquare L m) :=
  explicitMap2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) (AbsoluteGaloisGroup L)
    (KummerTensorSquare L m) (absoluteGaloisGroupMap τ) (kummerTensorBaseChange m τ)
    continuous_of_discreteTopology (kummerTensorBaseChange_smul m τ)

/-- Unfolding equation for `cohomBaseChange`. -/
theorem cohomBaseChange_def (τ : SeparableClosure F →ₐ[F] SeparableClosure L) :
    cohomBaseChange m τ =
      explicitMap2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) (AbsoluteGaloisGroup L)
        (KummerTensorSquare L m) (absoluteGaloisGroupMap τ) (kummerTensorBaseChange m τ)
        continuous_of_discreteTopology (kummerTensorBaseChange_smul m τ) :=
  rfl

/-- **Functoriality of `galoisSymbolUnmod` under arbitrary field extensions**: pullback along
$\tau : F^{\mathrm{s}} \to_F L^{\mathrm{s}}$ commutes with
`MilnorKGroup.map 2 (algebraMap F L)`. -/
theorem galoisSymbolUnmod_baseChange (hm : IsUnit (m : F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L) (x : MilnorKGroup F 2) :
    cohomBaseChange m τ (galoisSymbolUnmod F m hm x) =
      galoisSymbolUnmod L m (by simpa using hm.map (algebraMap F L))
        (MilnorKGroup.map 2 (algebraMap F L) x) := by
  let lhs := (cohomBaseChange m τ).comp (galoisSymbolUnmod F m hm)
  let rhs := (galoisSymbolUnmod L m (by simpa using hm.map (algebraMap F L))).comp
    (MilnorKGroup.map 2 (algebraMap F L))
  suffices lhs = rhs from DFunLike.congr_fun this x
  refine hom_ext_symbol₂ fun a b ↦ ?_
  change cohomBaseChange m τ (galoisSymbolUnmod F m hm (symbol₂ a b)) =
    galoisSymbolUnmod L m _ (MilnorKGroup.map 2 (algebraMap F L) (symbol₂ a b))
  rw [MilnorKGroup.map_symbol₂, galoisSymbolUnmod_symbol₂, galoisSymbolUnmod_symbol₂,
    kummerCupSymbol_def, kummerCupSymbol_def, cohomBaseChange_def,
    explicitMap2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
      (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology
      (kummerTensorPairing_smul F m) (AbsoluteGaloisGroup L) (KummerCoeff L m) (KummerCoeff L m)
      (KummerTensorSquare L m) (kummerTensorPairing L m) continuous_of_discreteTopology
      (kummerTensorPairing_smul L m) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange m τ)
      (kummerCoeffBaseChange m τ) (kummerTensorBaseChange m τ) continuous_of_discreteTopology
      continuous_of_discreteTopology continuous_of_discreteTopology (kummerCoeffBaseChange_smul m τ)
      (kummerCoeffBaseChange_smul m τ) (kummerTensorBaseChange_smul m τ) (fun _ _ ↦ rfl),
    explicitMap1_kummerMap, explicitMap1_kummerMap]

/-- **Functoriality of the mod-$m$ Galois symbol `galoisSymbol` under field extensions**. -/
theorem galoisSymbol_baseChange (hm : IsUnit (m : F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (q : QuotSMulTop (m : ℤ) (MilnorKGroup F 2)) :
    cohomBaseChange m τ (galoisSymbol F m hm q) =
      galoisSymbol L m (by simpa using hm.map (algebraMap F L))
        (QuotSMulTop.map (m : ℤ) (MilnorKGroup.map 2 (algebraMap F L)).toIntLinearMap q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [galoisSymbol_mk, QuotSMulTop.map_apply_mk, AddMonoidHom.coe_toIntLinearMap, galoisSymbol_mk,
    galoisSymbolUnmod_baseChange]

/-- Coefficient transport $\mu_m(F^{\mathrm{s}})^{\otimes 2} \to
\mu_m(L^{\mathrm{s}})^{\otimes 2}$ along an $F$-embedding $\sigma : L \to_F F^{\mathrm{s}}$ of a
separable algebraic extension. -/
@[expose]
noncomputable def kummerTensorMap (σ : L →ₐ[F] SeparableClosure F) :
    KummerTensorSquare F m →+ KummerTensorSquare L m :=
  ((equivTensorProduct L m).symm.toLinearMap.comp
    ((TensorProduct.map ((kummerCoeffMap F m L σ).toZModLinearMap m)
      ((kummerCoeffMap F m L σ).toZModLinearMap m)).comp
      (equivTensorProduct F m).toLinearMap)).toAddMonoidHom

/-- Action of `kummerTensorMap m σ` on pure tensors. -/
@[simp, grind =]
theorem kummerTensorMap_tmul (σ : L →ₐ[F] SeparableClosure F) (x y : KummerCoeff F m) :
    kummerTensorMap m σ (tmul F m x y) =
      tmul L m (kummerCoeffMap F m L σ x) (kummerCoeffMap F m L σ y) :=
  rfl

/-- Equivariance of `kummerTensorMap m σ` along `absoluteGaloisGroupEquivFixingSubgroup F L σ`. -/
theorem kummerTensorMap_smul (σ : L →ₐ[F] SeparableClosure F) (g : AbsoluteGaloisGroup L)
    (z : KummerTensorSquare F m) :
    kummerTensorMap m σ
        ((absoluteGaloisGroupEquivFixingSubgroup F L σ :
          AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) =
      g • kummerTensorMap m σ z := by
  refine inductionOn F m
    (motive := fun z ↦ kummerTensorMap m σ
      ((absoluteGaloisGroupEquivFixingSubgroup F L σ :
        AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) =
      g • kummerTensorMap m σ z)
    z (fun x y ↦ ?_) fun a b ha hb ↦ ?_
  · change kummerTensorMap m σ
        ((((absoluteGaloisGroupEquivFixingSubgroup F L σ :
          AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g :
            ↥σ.fieldRange.fixingSubgroup) : AbsoluteGaloisGroup F) • tmul F m x y) = _
    rw [smul_tmul, kummerTensorMap_tmul]
    change tmul L m
        (kummerCoeffMap F m L σ
          ((absoluteGaloisGroupEquivFixingSubgroup F L σ :
            AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g • x))
        (kummerCoeffMap F m L σ
          ((absoluteGaloisGroupEquivFixingSubgroup F L σ :
            AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup) g • y)) = _
    rw [kummerCoeffMap_smul, kummerCoeffMap_smul, kummerTensorMap_tmul, smul_tmul]
  · rw [smul_add, map_add, map_add, smul_add, ha, hb]

/-- Galois restriction $\mathrm{res}_{L/F, \sigma} : H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2}) \to
H^2_{\mathrm{cont}}(G_L, \mu_m^{\otimes 2})$ along an $F$-embedding
$\sigma : L \to_F F^{\mathrm{s}}$ of a separable algebraic extension. -/
@[expose]
noncomputable def cohomRes (σ : L →ₐ[F] SeparableClosure F) :
    H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) →+
      H2 (AbsoluteGaloisGroup L) (KummerTensorSquare L m) :=
  (explicitMap2 (↥σ.fieldRange.fixingSubgroup) (KummerTensorSquare F m) (AbsoluteGaloisGroup L)
    (KummerTensorSquare L m)
    (absoluteGaloisGroupEquivFixingSubgroup F L σ :
      AbsoluteGaloisGroup L →ₜ* ↥σ.fieldRange.fixingSubgroup)
    (kummerTensorMap m σ) continuous_of_discreteTopology (kummerTensorMap_smul m σ)).comp
    (explicitRes2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) σ.fieldRange.fixingSubgroup)

/-- **Restriction functoriality of `galoisSymbolUnmod` along separable algebraic extensions**. -/
theorem galoisSymbolUnmod_res (hm : IsUnit (m : F)) (σ : L →ₐ[F] SeparableClosure F)
    (x : MilnorKGroup F 2) :
    cohomRes m σ (galoisSymbolUnmod F m hm x) =
      galoisSymbolUnmod L m (by simpa using hm.map (algebraMap F L))
        (MilnorKGroup.map 2 (algebraMap F L) x) := by
  let lhs := (cohomRes m σ).comp (galoisSymbolUnmod F m hm)
  let rhs := (galoisSymbolUnmod L m (by simpa using hm.map (algebraMap F L))).comp
    (MilnorKGroup.map 2 (algebraMap F L))
  suffices lhs = rhs from DFunLike.congr_fun this x
  refine hom_ext_symbol₂ fun a b ↦ ?_
  let S := σ.fieldRange.fixingSubgroup
  have hS_smul : ∀ (s : ↥S) (u v : KummerCoeff F m),
      kummerTensorPairing F m (s • u) (s • v) = s • kummerTensorPairing F m u v :=
    fun s u v ↦ kummerTensorPairing_smul F m (s : AbsoluteGaloisGroup F) u v
  have hres : explicitRes2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) S
      (kummerCupSymbol F m hm a b) =
    explicitCup11 (↥S) (KummerCoeff F m) (KummerCoeff F m) (KummerTensorSquare F m)
      (kummerTensorPairing F m) continuous_of_discreteTopology hS_smul
      (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) S (kummerMap F m hm a).toAdd)
      (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) S (kummerMap F m hm b).toAdd) :=
    explicitRes2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F m) (KummerCoeff F m)
      (KummerTensorSquare F m) S (kummerTensorPairing F m) continuous_of_discreteTopology
      (kummerTensorPairing_smul F m) _ _
  have hmap : explicitMap2 (↥S) (KummerTensorSquare F m) (AbsoluteGaloisGroup L)
      (KummerTensorSquare L m)
      (absoluteGaloisGroupEquivFixingSubgroup F L σ : AbsoluteGaloisGroup L →ₜ* ↥S)
      (kummerTensorMap m σ) continuous_of_discreteTopology (kummerTensorMap_smul m σ)
      (explicitCup11 (↥S) (KummerCoeff F m) (KummerCoeff F m) (KummerTensorSquare F m)
        (kummerTensorPairing F m) continuous_of_discreteTopology hS_smul
        (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) S (kummerMap F m hm a).toAdd)
        (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F m) S (kummerMap F m hm b).toAdd)) =
      kummerCupSymbol L m (by simpa using hm.map (algebraMap F L))
        (Units.map (algebraMap F L).toMonoidHom a)
        (Units.map (algebraMap F L).toMonoidHom b) := by
    rw [explicitMap2_explicitCup11 (↥S) (KummerCoeff F m) (KummerCoeff F m)
        (KummerTensorSquare F m) (kummerTensorPairing F m) continuous_of_discreteTopology hS_smul
        (AbsoluteGaloisGroup L) (KummerCoeff L m) (KummerCoeff L m) (KummerTensorSquare L m)
        (kummerTensorPairing L m) continuous_of_discreteTopology (kummerTensorPairing_smul L m)
        (absoluteGaloisGroupEquivFixingSubgroup F L σ : AbsoluteGaloisGroup L →ₜ* ↥S)
        (kummerCoeffMap F m L σ) (kummerCoeffMap F m L σ) (kummerTensorMap m σ)
        continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
        (kummerCoeffMap_smul F m L σ) (kummerCoeffMap_smul F m L σ) (kummerTensorMap_smul m σ)
        (fun _ _ ↦ rfl),
      ← toAdd_kummerRes, ← toAdd_kummerRes, kummerRes_kummerMap, kummerRes_kummerMap,
      kummerCupSymbol_def]
  change cohomRes m σ (galoisSymbolUnmod F m hm (symbol₂ a b)) =
    galoisSymbolUnmod L m _ (MilnorKGroup.map 2 (algebraMap F L) (symbol₂ a b))
  rw [MilnorKGroup.map_symbol₂, galoisSymbolUnmod_symbol₂, galoisSymbolUnmod_symbol₂, cohomRes,
    AddMonoidHom.comp_apply, hres, hmap]
  rfl

/-- **Restriction functoriality of `galoisSymbol` along separable algebraic extensions**. -/
theorem galoisSymbol_res (hm : IsUnit (m : F)) (σ : L →ₐ[F] SeparableClosure F)
    (q : QuotSMulTop (m : ℤ) (MilnorKGroup F 2)) :
    cohomRes m σ (galoisSymbol F m hm q) =
      galoisSymbol L m (by simpa using hm.map (algebraMap F L))
        (QuotSMulTop.map (m : ℤ) (MilnorKGroup.map 2 (algebraMap F L)).toIntLinearMap q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [galoisSymbol_mk, QuotSMulTop.map_apply_mk, AddMonoidHom.coe_toIntLinearMap, galoisSymbol_mk,
    galoisSymbolUnmod_res]

end ExtensionFunctoriality

/-! ### 4. Multiplicative Transition Maps and Tate's Level-Compatibility Identity -/

section LevelCompatibility

variable (F : Type*) [Field F]

/-- When $m \mid \ell$, `KummerTensorSquare F m` is annihilated by $\ell$. -/
theorem nsmul_kummerTensorSquare_of_dvd {m ℓ : ℕ} (h : m ∣ ℓ) (z : KummerTensorSquare F m) :
    ℓ • z = 0 := by
  obtain ⟨d, rfl⟩ := h
  rw [mul_comm, mul_nsmul', nsmul_kummerTensorSquare_eq_zero, nsmul_zero]

/-- Auxiliary $(\mathbb{Z}/\ell\mathbb{Z})$-module structure on `KummerTensorSquare F m` when
`Fact (m ∣ ℓ)` holds. -/
@[instance_reducible, expose]
noncomputable def instModuleZModFactDvd {m ℓ : ℕ} [Fact (m ∣ ℓ)] :
    Module (ZMod ℓ) (KummerTensorSquare F m) :=
  AddCommGroup.zmodModule (nsmul_kummerTensorSquare_of_dvd F Fact.out)

attribute [local instance] instModuleZModFactDvd

/-- Underlying $(\mathbb{Z}/\ell\mathbb{Z})$-bilinear map sending $(x, y) \mapsto
x^{\ell / m} \otimes y^{\ell / m}$ for $m \mid \ell$. -/
@[expose]
noncomputable def kummerTensorPowBilinear {m ℓ : ℕ} (h : m ∣ ℓ) [Fact (m ∣ ℓ)] :
    KummerCoeff F ℓ →ₗ[ZMod ℓ] KummerCoeff F ℓ →ₗ[ZMod ℓ] KummerTensorSquare F m :=
  LinearMap.mk₂ (ZMod ℓ) (fun x y ↦ tmul F m (kummerCoeffPow F h x) (kummerCoeffPow F h y))
    (fun x₁ x₂ y ↦ by rw [map_add, add_tmul_kummer])
    (fun r x y ↦ by
      let k : ℤ := ZMod.cast r
      have hk : (k : ZMod ℓ) = r := ZMod.intCast_zmod_cast r
      rw [← hk, Int.cast_smul_eq_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod m) k,
        smul_tmul_left_zmod, Int.cast_smul_eq_zsmul (ZMod m) k,
        Int.cast_smul_eq_zsmul (ZMod ℓ) k])
    (fun x y₁ y₂ ↦ by rw [map_add, tmul_add_kummer])
    (fun r x y ↦ by
      let k : ℤ := ZMod.cast r
      have hk : (k : ZMod ℓ) = r := ZMod.intCast_zmod_cast r
      rw [← hk, Int.cast_smul_eq_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod m) k,
        tmul_smul_right_zmod, Int.cast_smul_eq_zsmul (ZMod m) k,
        Int.cast_smul_eq_zsmul (ZMod ℓ) k])

/-- Underlying additive homomorphism $\mu_\ell^{\otimes 2} \to_+ \mu_m^{\otimes 2}$ for
$m \mid \ell$, induced on both tensor factors by `TauCeti.kummerCoeffPow F h`. -/
@[expose]
noncomputable def kummerTensorPowAddHom {m ℓ : ℕ} (h : m ∣ ℓ) :
    KummerTensorSquare F ℓ →+ KummerTensorSquare F m :=
  have : Fact (m ∣ ℓ) := ⟨h⟩
  ((TensorProduct.lift (kummerTensorPowBilinear F h)).comp
    (equivTensorProduct F ℓ).toLinearMap).toAddMonoidHom

/-- Action of `kummerTensorPowAddHom F h` on pure tensors. -/
@[simp, grind =]
theorem kummerTensorPowAddHom_tmul {m ℓ : ℕ} (h : m ∣ ℓ) (x y : KummerCoeff F ℓ) :
    kummerTensorPowAddHom F h (tmul F ℓ x y) =
      tmul F m (kummerCoeffPow F h x) (kummerCoeffPow F h y) := by
  have : Fact (m ∣ ℓ) := ⟨h⟩
  change TensorProduct.lift (kummerTensorPowBilinear F h)
    (equivTensorProduct F ℓ (tmul F ℓ x y)) = _
  rw [equivTensorProduct_tmul, TensorProduct.lift.tmul]
  rfl

/-- $G_F$-equivariant transition homomorphism $\rho_{\ell, m} : \mu_\ell^{\otimes 2} \to
\mu_m^{\otimes 2}$ for $m \mid \ell$, induced on **both** tensor factors by the $(\ell / m)$-th
power map $\zeta \mapsto \zeta^{\ell / m}$ (`TauCeti.kummerCoeffPow F h`). -/
@[expose]
noncomputable def kummerTensorPow {m ℓ : ℕ} (h : m ∣ ℓ) :
    KummerTensorSquare F ℓ →+[AbsoluteGaloisGroup F] KummerTensorSquare F m :=
  { kummerTensorPowAddHom F h with
    map_smul' := fun g z ↦ by
      refine inductionOn F ℓ
        (motive := fun z ↦ kummerTensorPowAddHom F h (g • z) =
          g • kummerTensorPowAddHom F h z)
        z (fun x y ↦ ?_) fun a b ha hb ↦ ?_
      · rw [smul_tmul, kummerTensorPowAddHom_tmul, kummerTensorPowAddHom_tmul, map_smul, map_smul,
          smul_tmul]
      · rw [smul_add, map_add, map_add, smul_add, ha, hb] }

/-- Action of `kummerTensorPow F h` on pure tensors: $x \otimes y \mapsto x^{\ell / m} \otimes
y^{\ell / m}$. -/
@[simp, grind =]
theorem kummerTensorPow_tmul {m ℓ : ℕ} (h : m ∣ ℓ) (x y : KummerCoeff F ℓ) :
    kummerTensorPow F h (tmul F ℓ x y) =
      tmul F m (kummerCoeffPow F h x) (kummerCoeffPow F h y) :=
  kummerTensorPowAddHom_tmul F h x y

/-- Identity law for `kummerTensorPow` at a nonzero modulus $m \neq 0$. -/
@[simp]
theorem kummerTensorPow_id {m : ℕ} (hm0 : m ≠ 0) :
    kummerTensorPow F (dvd_rfl : m ∣ m) = DistribMulActionHom.id (AbsoluteGaloisGroup F) := by
  have hpow : ∀ x : KummerCoeff F m, kummerCoeffPow F (dvd_rfl : m ∣ m) x = x := fun x ↦ by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [coe_toMul_kummerCoeffPow, Nat.div_self (Nat.pos_of_ne_zero hm0), pow_one]
  refine DistribMulActionHom.ext fun z ↦ ?_
  have heq := addMonoidHom_ext F m (f₁ := (kummerTensorPow F (dvd_rfl : m ∣ m)).toAddMonoidHom)
    (f₂ := AddMonoidHom.id _) fun x y ↦ by
      change kummerTensorPow F dvd_rfl (tmul F m x y) = tmul F m x y
      rw [kummerTensorPow_tmul, hpow, hpow]
  exact DFunLike.congr_fun heq z

/-- Composition functoriality $\rho_{m, k} \circ \rho_{\ell, m} = \rho_{\ell, k}$ for $k \mid m$,
$m \mid \ell$, and $k \neq 0$. -/
theorem kummerTensorPow_comp {k m ℓ : ℕ} (hk0 : k ≠ 0) (hkm : k ∣ m) (hmℓ : m ∣ ℓ) :
    (kummerTensorPow F hkm).comp (kummerTensorPow F hmℓ) =
      kummerTensorPow F (dvd_trans hkm hmℓ) := by
  have hdiv : (ℓ / m) * (m / k) = ℓ / k := by
    obtain ⟨a, rfl⟩ := hkm
    obtain ⟨b, rfl⟩ := hmℓ
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases ha : a = 0
    · subst ha
      simp
    · have hm_pos : 0 < k * a := Nat.mul_pos hk_pos (Nat.pos_of_ne_zero ha)
      rw [Nat.mul_div_cancel_left b hm_pos, Nat.mul_div_cancel_left a hk_pos, mul_assoc,
        Nat.mul_div_cancel_left (a * b) hk_pos, mul_comm]
  have hpow : ∀ x : KummerCoeff F ℓ,
      kummerCoeffPow F hkm (kummerCoeffPow F hmℓ x) =
        kummerCoeffPow F (dvd_trans hkm hmℓ) x := fun x ↦ by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [coe_toMul_kummerCoeffPow, coe_toMul_kummerCoeffPow, coe_toMul_kummerCoeffPow, ← pow_mul,
      hdiv]
  refine DistribMulActionHom.ext fun z ↦ ?_
  have heq := addMonoidHom_ext F ℓ
    (f₁ := ((kummerTensorPow F hkm).comp (kummerTensorPow F hmℓ)).toAddMonoidHom)
    (f₂ := (kummerTensorPow F (dvd_trans hkm hmℓ)).toAddMonoidHom) fun x y ↦ by
      change kummerTensorPow F hkm (kummerTensorPow F hmℓ (tmul F ℓ x y)) =
        kummerTensorPow F (dvd_trans hkm hmℓ) (tmul F ℓ x y)
      rw [kummerTensorPow_tmul, kummerTensorPow_tmul, kummerTensorPow_tmul, hpow, hpow]
  exact DFunLike.congr_fun heq z

/-- Cohomology transition homomorphism $r_{\ell, m} : H^2_{\mathrm{cont}}(G_F, \mu_\ell^{\otimes 2})
\to H^2_{\mathrm{cont}}(G_F, \mu_m^{\otimes 2})$ for $m \mid \ell$. -/
@[expose]
noncomputable def cohomTransition {m ℓ : ℕ} (h : m ∣ ℓ) :
    H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ) →+
      H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F m) :=
  explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ) (kummerTensorPow F h)
    continuous_of_discreteTopology

/-- Unfolding equation for `cohomTransition`. -/
theorem cohomTransition_def {m ℓ : ℕ} (h : m ∣ ℓ) :
    cohomTransition F h =
      explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ) (kummerTensorPow F h)
        continuous_of_discreteTopology :=
  rfl

private lemma explicitCoeff2_congr {m ℓ : ℕ}
    {f₁ f₂ : KummerTensorSquare F ℓ →+[AbsoluteGaloisGroup F] KummerTensorSquare F m}
    (h : f₁ = f₂) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ) f₁ hf₁ =
      explicitCoeff2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ) f₂ hf₂ := by
  subst h
  rfl

/-- Identity law $r_{m, m} = \mathrm{id}$ for $m \neq 0$. -/
@[simp]
theorem cohomTransition_id {m : ℕ} (hm0 : m ≠ 0) :
    cohomTransition F (dvd_rfl : m ∣ m) = AddMonoidHom.id _ := by
  rw [cohomTransition_def,
    explicitCoeff2_congr F (kummerTensorPow_id F hm0) continuous_of_discreteTopology continuous_id,
    explicitCoeff2_id]

/-- Composition functoriality $r_{m, k} \circ r_{\ell, m} = r_{\ell, k}$ for $k \mid m$,
$m \mid \ell$, and $k \neq 0$. -/
theorem cohomTransition_comp {k m ℓ : ℕ} (hk0 : k ≠ 0) (hkm : k ∣ m) (hmℓ : m ∣ ℓ) :
    (cohomTransition F hkm).comp (cohomTransition F hmℓ) =
      cohomTransition F (dvd_trans hkm hmℓ) := by
  rw [cohomTransition_def, cohomTransition_def, cohomTransition_def, ← explicitCoeff2_comp]
  exact explicitCoeff2_congr F (kummerTensorPow_comp F hk0 hkm hmℓ) _ _

/-- **Tate's level-compatibility identity (Tate 1976, §2)**: whenever $(\ell : F) \in F^\times$ and
$m \mid \ell$, the transition homomorphism $r_{\ell, m}$ carries $h^{\mathrm{unmod}}_{F, \ell}(x)$
to $h^{\mathrm{unmod}}_{F, m}(x)$ for every $x \in K_2^{\mathrm{M}}(F)$. -/
theorem cohomTransition_galoisSymbolUnmod {m ℓ : ℕ} (h : m ∣ ℓ) (hℓ : IsUnit (ℓ : F))
    (x : MilnorKGroup F 2) :
    cohomTransition F h (galoisSymbolUnmod F ℓ hℓ x) =
      galoisSymbolUnmod F m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hℓ) x := by
  let lhs := (cohomTransition F h).comp (galoisSymbolUnmod F ℓ hℓ)
  let rhs := galoisSymbolUnmod F m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hℓ)
  suffices lhs = rhs from DFunLike.congr_fun this x
  refine hom_ext_symbol₂ fun a b ↦ ?_
  change cohomTransition F h (galoisSymbolUnmod F ℓ hℓ (symbol₂ a b)) =
    galoisSymbolUnmod F m _ (symbol₂ a b)
  rw [galoisSymbolUnmod_symbol₂, galoisSymbolUnmod_symbol₂, kummerCupSymbol_def,
    kummerCupSymbol_def, cohomTransition_def,
    explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F ℓ) (KummerCoeff F ℓ)
      (KummerTensorSquare F ℓ) (KummerCoeff F m) (KummerCoeff F m) (KummerTensorSquare F m)
      (kummerTensorPairing F ℓ) continuous_of_discreteTopology (kummerTensorPairing_smul F ℓ)
      (kummerTensorPairing F m) continuous_of_discreteTopology (kummerTensorPairing_smul F m)
      (kummerCoeffPow F h) (kummerCoeffPow F h) (kummerTensorPow F h)
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      (fun u v ↦ kummerTensorPow_tmul F h u v),
    explicitCoeff1_kummerCoeffPow_kummerMap hℓ h a,
    explicitCoeff1_kummerCoeffPow_kummerMap hℓ h b]

/-- Reduction homomorphism $K_2^{\mathrm{M}}(F) / \ell K_2^{\mathrm{M}}(F) \to
K_2^{\mathrm{M}}(F) / m K_2^{\mathrm{M}}(F)$ for $m \mid \ell$. -/
@[expose]
noncomputable def milnorK2ModTransition {m ℓ : ℕ} (h : m ∣ ℓ) :
    QuotSMulTop (ℓ : ℤ) (MilnorKGroup F 2) →+ QuotSMulTop (m : ℤ) (MilnorKGroup F 2) :=
  (Submodule.mapQ ((ℓ : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))
    ((m : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2))) LinearMap.id (by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨d, rfl⟩ := h
      refine ⟨(d : ℤ) • x, trivial, ?_⟩
      simp only [DistribSMul.toLinearMap_apply, LinearMap.id_apply, Nat.cast_mul]
      rw [← mul_smul, mul_comm])).toAddMonoidHom

/-- Evaluation of `milnorK2ModTransition F h` on quotient representatives. -/
@[simp]
theorem milnorK2ModTransition_mk {m ℓ : ℕ} (h : m ∣ ℓ) (x : MilnorKGroup F 2) :
    milnorK2ModTransition F h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  rfl

/-- Compatibility of mod-$\ell$ and mod-$m$ Galois symbols under $m \mid \ell$. -/
theorem cohomTransition_galoisSymbol {m ℓ : ℕ} (h : m ∣ ℓ) (hℓ : IsUnit (ℓ : F))
    (q : QuotSMulTop (ℓ : ℤ) (MilnorKGroup F 2)) :
    cohomTransition F h (galoisSymbol F ℓ hℓ q) =
      galoisSymbol F m (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hℓ)
        (milnorK2ModTransition F h q) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [milnorK2ModTransition_mk, galoisSymbol_mk, galoisSymbol_mk]
  exact cohomTransition_galoisSymbolUnmod F h hℓ x

/-- **Single-step $p$-primary compatibility**:
$r_{p^{n+1}, p^n}(h^{\mathrm{unmod}}_{F, p^{n+1}}(x)) = h^{\mathrm{unmod}}_{F, p^n}(x)$ for
$(p : F) \in F^\times$, all $n \in \mathbb{N}$, and all $x \in K_2^{\mathrm{M}}(F)$. -/
theorem cohomTransition_step_galoisSymbolUnmod {p : ℕ} (hp : IsUnit (p : F)) (n : ℕ)
    (x : MilnorKGroup F 2) :
    cohomTransition F (pow_dvd_pow p (Nat.le_succ n))
        (galoisSymbolUnmod F (p ^ (n + 1)) (by simpa using hp.pow (n + 1)) x) =
      galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) x :=
  cohomTransition_galoisSymbolUnmod F (pow_dvd_pow p (Nat.le_succ n))
    (by simpa using hp.pow (n + 1)) x

/-- **General $p$-primary tower compatibility**: for $(p : F) \in F^\times$ and $m \le n$,
$r_{p^n, p^m}(h^{\mathrm{unmod}}_{F, p^n}(x)) = h^{\mathrm{unmod}}_{F, p^m}(x)$ for every
$x \in K_2^{\mathrm{M}}(F)$. -/
theorem cohomTransition_pow_le_galoisSymbolUnmod {p : ℕ} (hp : IsUnit (p : F)) {m n : ℕ}
    (hmn : m ≤ n) (x : MilnorKGroup F 2) :
    cohomTransition F (pow_dvd_pow p hmn)
        (galoisSymbolUnmod F (p ^ n) (by simpa using hp.pow n) x) =
      galoisSymbolUnmod F (p ^ m) (by simpa using hp.pow m) x :=
  cohomTransition_galoisSymbolUnmod F (pow_dvd_pow p hmn) (by simpa using hp.pow n) x

/-- Compatibility of `cohomBaseChange` with `cohomTransition` along any embedding of separable
closures $\tau : F^{\mathrm{s}} \to_F L^{\mathrm{s}}$ for $m \mid \ell$. -/
theorem cohomTransition_cohomBaseChange {L : Type*} [Field L] [Algebra F L] {m ℓ : ℕ}
    (h : m ∣ ℓ) (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (c : H2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ)) :
    cohomTransition L h (cohomBaseChange ℓ τ c) =
      cohomBaseChange m τ (cohomTransition F h c) := by
  have hpow_bc : ∀ x : KummerCoeff F ℓ,
      kummerCoeffPow L h (kummerCoeffBaseChange ℓ τ x) =
        kummerCoeffBaseChange m τ (kummerCoeffPow F h x) := fun x ↦ by
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    simp [coe_toMul_kummerCoeffPow, toMul_kummerCoeffBaseChange]
  have hf_eq : (kummerTensorPow L h).toAddMonoidHom.comp (kummerTensorBaseChange ℓ τ) =
      (kummerTensorBaseChange m τ).comp (kummerTensorPow F h).toAddMonoidHom :=
    addMonoidHom_ext F ℓ fun x y ↦ by
      simp [AddMonoidHom.comp_apply, hpow_bc]
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    rw [cohomBaseChange_def, cohomBaseChange_def, cohomTransition_def, cohomTransition_def,
      explicitMap2_mk, explicitCoeff2_mk, explicitCoeff2_mk, explicitMap2_mk]
    let zL := cocyclesMap2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ)
      (AbsoluteGaloisGroup L) (KummerTensorSquare L ℓ) (absoluteGaloisGroupMap τ)
      (kummerTensorBaseChange ℓ τ) continuous_of_discreteTopology
      (kummerTensorBaseChange_smul ℓ τ) z
    let zF := cocyclesMap2 (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ)
      (AbsoluteGaloisGroup F) (KummerTensorSquare F m) (ContinuousMonoidHom.id _)
      (kummerTensorPow F h) continuous_of_discreteTopology
      (fun g w ↦ (kummerTensorPow F h).map_smul g w) z
    refine congrArg (fun w : Z2 (AbsoluteGaloisGroup L) (KummerTensorSquare L m) ↦
      (w : H2 (AbsoluteGaloisGroup L) (KummerTensorSquare L m)))
      (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    have hL1 := cocyclesMap2_apply (AbsoluteGaloisGroup L) (KummerTensorSquare L ℓ)
      (AbsoluteGaloisGroup L) (KummerTensorSquare L m) (ContinuousMonoidHom.id _)
      (kummerTensorPow L h) continuous_of_discreteTopology
      (fun g w ↦ (kummerTensorPow L h).map_smul g w) zL g₁ g₂
    have hL2 := cocyclesMap2_apply (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ)
      (AbsoluteGaloisGroup L) (KummerTensorSquare L ℓ) (absoluteGaloisGroupMap τ)
      (kummerTensorBaseChange ℓ τ) continuous_of_discreteTopology (kummerTensorBaseChange_smul ℓ τ)
      z g₁ g₂
    have hR1 := cocyclesMap2_apply (AbsoluteGaloisGroup F) (KummerTensorSquare F m)
      (AbsoluteGaloisGroup L) (KummerTensorSquare L m) (absoluteGaloisGroupMap τ)
      (kummerTensorBaseChange m τ) continuous_of_discreteTopology (kummerTensorBaseChange_smul m τ)
      zF g₁ g₂
    have hR2 := cocyclesMap2_apply (AbsoluteGaloisGroup F) (KummerTensorSquare F ℓ)
      (AbsoluteGaloisGroup F) (KummerTensorSquare F m) (ContinuousMonoidHom.id _)
      (kummerTensorPow F h) continuous_of_discreteTopology
      (fun g w ↦ (kummerTensorPow F h).map_smul g w) z
      (absoluteGaloisGroupMap τ g₁) (absoluteGaloisGroupMap τ g₂)
    exact (hL1.trans (congrArg (kummerTensorPow L h) hL2)).trans
      ((DFunLike.congr_fun hf_eq _).trans
        (hR1.trans (congrArg (kummerTensorBaseChange m τ) hR2)).symm)

end LevelCompatibility

end PaperLib.NumberTheory.Iwasawa.ProjectiveGaloisSymbol
