module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Extension


/-!
# Parabolic Verma Modules, Characteristic Cycle Multiplicities, and Companion Induction

Parabolic Verma modules $M_P(M) = \mathrm{U}(\mathfrak{g}) \otimes_{\mathrm{U}(\mathfrak{p})} M$ via
`TauCeti.BalancedExtension`, Frobenius reciprocity, poset-unitriangular characteristic cycle
specializations, codimension $\le 2$ BGG resolution multiplicities, and companion cycle induction.

## Main definitions
- `PaperLib.LieSubalgebra.ParabolicVermaModule`, `PaperLib.LieSubalgebra.parabolicVermaTmul`,
  `PaperLib.LieSubalgebra.parabolicVermaIncl`, `PaperLib.LieSubalgebra.parabolicVermaLift`,
  `PaperLib.LieSubalgebra.parabolicVermaLiftEquiv`, `PaperLib.LieSubalgebra.parabolicVermaTopEquiv`.
- `PaperLib.RepresentationTheory.steinbergCycleBasis`,
  `PaperLib.RepresentationTheory.IsPosetUnitriangular`,
  `PaperLib.RepresentationTheory.IsNonnegPosetUnitriangular`,
  `PaperLib.RepresentationTheory.bggWeightedTmul`,
  `PaperLib.RepresentationTheory.IsCharacteristicCycleSpecialization`,
  `PaperLib.RepresentationTheory.cycleExpansion`,
  `PaperLib.RepresentationTheory.openBruhatInterval`,
  `PaperLib.RepresentationTheory.openParabolicBruhatInterval`,
  `PaperLib.RepresentationTheory.downwardNonMaxReflections`,
  `PaperLib.RepresentationTheory.parabolicBGGResolutionMult`,
  `PaperLib.RepresentationTheory.SatisfiesParabolicBGGResolution`.

## Main results
- `PaperLib.LieSubalgebra.parabolicVermaLiftEquiv`,
  `PaperLib.LieSubalgebra.parabolicVermaTopEquiv`.
- `PaperLib.RepresentationTheory.linearIndependent_cycleExpansion_of_isPosetUnitriangular`,
  `PaperLib.RepresentationTheory.bggVermaMult_codim_one`,
  `PaperLib.RepresentationTheory.bggVermaMult_codim_two_of_card_eq_two`,
  `PaperLib.RepresentationTheory.bggVermaMult_codim_two_of_card_eq_one`.
- `PaperLib.RepresentationTheory.charCycleMult_codim_one_eq_zero`,
  `PaperLib.RepresentationTheory.vermaCycleMult_codim_two_full_eq`,
  `PaperLib.RepresentationTheory.componentCycleMult_codim_two_full_pos`,
  `PaperLib.RepresentationTheory.charCycleMult_codim_two_not_full_eq_one`,
  `PaperLib.RepresentationTheory.companionCycleVec_codim_one_eq`,
  `PaperLib.RepresentationTheory.companionCycleVec_codim_two_full_eq`,
  `PaperLib.RepresentationTheory.companionCycleVec_codim_two_not_full_eq`.

## References
- J. E. Humphreys, *Representations of Semisimple Lie Algebras in the BGG Category $\mathcal{O}$*,
  Graduate Studies in Mathematics 94, American Mathematical Society, 2008.
  DOI: `10.1090/gsm/094`.
- N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser, 2009.
  DOI: `10.1007/978-0-8176-4938-8`.
- A. Rocha-Caridi, *Splitting criteria for $\mathfrak{g}$-modules induced from a parabolic and the
  Bernšteĭn–Gel'fand–Gel'fand resolution of a finite-dimensional, irreducible
  $\mathfrak{g}$-module*, Trans. Amer. Math. Soc. 262 (1980), 335–366.
  DOI: `10.1090/s0002-9947-1980-0586721-0`.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
  DOI: `10.1007/978-1-4612-6398-2`.
-/

public section

namespace PaperLib.LieSubalgebra
universe u v w u₄
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Type synonym equipping a Lie $L$-module $M$ with `UniversalEnvelopingAlgebra.asModule`. -/
@[expose] def EnvelopingModuleCarrier (_R : Type u) (_L : Type v) (M : Type w) : Type w := M
section CarrierInstances
variable {R : Type u} {L : Type v} {M : Type w}
/-- Additive group structure on `PaperLib.LieSubalgebra.EnvelopingModuleCarrier`. -/
instance instAddCommGroupEnvelopingModuleCarrier [AddCommGroup M] :
    AddCommGroup (EnvelopingModuleCarrier R L M) := inferInstanceAs (AddCommGroup M)
/-- Base-ring module structure on `PaperLib.LieSubalgebra.EnvelopingModuleCarrier`. -/
instance instModuleScalarEnvelopingModuleCarrier [CommRing R] [AddCommGroup M]
    [Module R M] : Module R (EnvelopingModuleCarrier R L M) := inferInstanceAs (Module R M)
/-- Lie ring module structure on `PaperLib.LieSubalgebra.EnvelopingModuleCarrier`. -/
instance instLieRingModuleEnvelopingModuleCarrier [LieRing L] [AddCommGroup M]
    [LieRingModule L M] :
    LieRingModule L (EnvelopingModuleCarrier R L M) := inferInstanceAs (LieRingModule L M)
/-- Lie module structure on `PaperLib.LieSubalgebra.EnvelopingModuleCarrier`. -/
@[expose] instance instLieModuleEnvelopingModuleCarrier [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    LieModule R L (EnvelopingModuleCarrier R L M) := inferInstanceAs (LieModule R L M)
/-- Canonical $\mathrm{U}(L)$-module structure on
`PaperLib.LieSubalgebra.EnvelopingModuleCarrier`. -/
noncomputable instance instModuleEnvelopingModuleCarrier [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    Module (UniversalEnvelopingAlgebra R L) (EnvelopingModuleCarrier R L M) :=
  TauCeti.UniversalEnvelopingAlgebra.asModule R L M
/-- Compatible $R$-scalar tower on `PaperLib.LieSubalgebra.EnvelopingModuleCarrier`. -/
@[expose] instance instIsScalarTowerEnvelopingModuleCarrier [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    IsScalarTower R (UniversalEnvelopingAlgebra R L) (EnvelopingModuleCarrier R L M) :=
  TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule R L M
end CarrierInstances
/-- Additive equivalence identifying $M$ with
`PaperLib.LieSubalgebra.EnvelopingModuleCarrier R L M`. -/
@[expose] def toEnvelopingModuleCarrier (R : Type u) (L : Type v) {M : Type w} [AddCommGroup M] :
    M ≃+ EnvelopingModuleCarrier R L M := AddEquiv.refl M

section ParabolicVerma
variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] (P : LieSubalgebra R L)
/-- The induced Lie module $\mathrm{U}(L) \otimes_{\mathrm{U}(P)} M$ from a Lie module $M$ over a
Lie subalgebra $P \le L$ via `TauCeti.BalancedExtension` (a parabolic Verma module when $P$ is a
parabolic subalgebra). -/
abbrev ParabolicVermaModule (M : Type w) [AddCommGroup M] [Module R M]
    [LieRingModule P M] [LieModule R P M] : Type (max u v w) :=
  TauCeti.BalancedExtension (TauCeti.UniversalEnvelopingAlgebra.map R P.incl).toRingHom
    (EnvelopingModuleCarrier R P M)
variable {M : Type w} [AddCommGroup M] [Module R M] [LieRingModule P M] [LieModule R P M]
/-- $R$-module structure on `PaperLib.LieSubalgebra.ParabolicVermaModule P M`. -/
noncomputable instance instModuleParabolicVermaModule :
    Module R (ParabolicVermaModule P M) :=
  Module.compHom (ParabolicVermaModule P M) (algebraMap R (UniversalEnvelopingAlgebra R L))
/-- Compatible $R$-scalar tower on `PaperLib.LieSubalgebra.ParabolicVermaModule P M`. -/
@[expose] instance instIsScalarTowerParabolicVermaModule :
    IsScalarTower R (UniversalEnvelopingAlgebra R L) (ParabolicVermaModule P M) where
  smul_assoc r u x := by
    change (r • u) • x = algebraMap R (UniversalEnvelopingAlgebra R L) r • (u • x)
    rw [Algebra.smul_def, mul_smul]
/-- Lie ring module structure of $L$ on `PaperLib.LieSubalgebra.ParabolicVermaModule P M`. -/
noncomputable instance instLieRingModuleParabolicVermaModule :
    LieRingModule L (ParabolicVermaModule P M) :=
  TauCeti.UniversalEnvelopingAlgebra.asLieRingModule R L (ParabolicVermaModule P M)
/-- $R$-linear Lie module structure of $L$ on `PaperLib.LieSubalgebra.ParabolicVermaModule P M`. -/
@[expose] noncomputable instance instLieModuleParabolicVermaModule :
    LieModule R L (ParabolicVermaModule P M) :=
  TauCeti.UniversalEnvelopingAlgebra.asLieModule R L (ParabolicVermaModule P M)
/-- Elementary balanced pure tensor $u \otimes_{\mathrm{U}(P)} m$ in $M_P(M)$. -/
@[expose] noncomputable def parabolicVermaTmul (u : UniversalEnvelopingAlgebra R L) (m : M) :
    ParabolicVermaModule P M :=
  TauCeti.BalancedExtension.tmul (TauCeti.UniversalEnvelopingAlgebra.map R P.incl).toRingHom
    u (toEnvelopingModuleCarrier R P m)
/-- Definitional formula for `PaperLib.LieSubalgebra.parabolicVermaTmul`. -/
theorem parabolicVermaTmul_def (u : UniversalEnvelopingAlgebra R L) (m : M) :
    parabolicVermaTmul P u m = TauCeti.BalancedExtension.tmul
      (TauCeti.UniversalEnvelopingAlgebra.map R P.incl).toRingHom
      u (toEnvelopingModuleCarrier R P m) := rfl
/-- Left zero absorption $0 \otimes_{\mathrm{U}(P)} m = 0$ in $M_P(M)$. -/
@[simp, grind =] theorem zero_parabolicVermaTmul (m : M) : parabolicVermaTmul P 0 m = 0 :=
  TauCeti.BalancedExtension.zero_tmul (toEnvelopingModuleCarrier R P m)
/-- Right zero absorption $u \otimes_{\mathrm{U}(P)} 0 = 0$ in $M_P(M)$. -/
@[simp, grind =] theorem parabolicVermaTmul_zero (u : UniversalEnvelopingAlgebra R L) :
    parabolicVermaTmul P u (0 : M) = 0 := TauCeti.BalancedExtension.tmul_zero u
/-- Left additivity $(u_1 + u_2) \otimes m = u_1 \otimes m + u_2 \otimes m$ in $M_P(M)$. -/
@[simp, grind =] theorem parabolicVermaTmul_add_left (u₁ u₂ : UniversalEnvelopingAlgebra R L)
    (m : M) : parabolicVermaTmul P (u₁ + u₂) m =
      parabolicVermaTmul P u₁ m + parabolicVermaTmul P u₂ m :=
  TauCeti.BalancedExtension.add_tmul u₁ u₂ (toEnvelopingModuleCarrier R P m)
/-- Right additivity $u \otimes (m_1 + m_2) = u \otimes m_1 + u \otimes m_2$ in $M_P(M)$. -/
@[simp, grind =] theorem parabolicVermaTmul_add_right (u : UniversalEnvelopingAlgebra R L)
    (m₁ m₂ : M) : parabolicVermaTmul P u (m₁ + m₂) =
      parabolicVermaTmul P u m₁ + parabolicVermaTmul P u m₂ :=
  TauCeti.BalancedExtension.tmul_add u
    (toEnvelopingModuleCarrier R P m₁) (toEnvelopingModuleCarrier R P m₂)
/-- Left $\mathrm{U}(L)$-action on pure tensors: $g \cdot (u \otimes m) = (g u) \otimes m$. -/
@[simp, grind =] theorem smul_parabolicVermaTmul (g u : UniversalEnvelopingAlgebra R L) (m : M) :
    g • parabolicVermaTmul P u m = parabolicVermaTmul P (g * u) m :=
  TauCeti.BalancedExtension.smul_tmul g u (toEnvelopingModuleCarrier R P m)
/-- $\mathrm{U}(P)$-balancing $(u \cdot \mathrm{map}(p)) \otimes m = u \otimes (p \cdot m)$. -/
@[simp, grind =] theorem parabolicVermaTmul_smul_map (u : UniversalEnvelopingAlgebra R L)
    (p : UniversalEnvelopingAlgebra R P) (m : M) :
    parabolicVermaTmul P (u * TauCeti.UniversalEnvelopingAlgebra.map R P.incl p) m =
      parabolicVermaTmul P u (TauCeti.UniversalEnvelopingAlgebra.representation R P M p m) := by
  have hp : p • toEnvelopingModuleCarrier R P m = toEnvelopingModuleCarrier R P
      (TauCeti.UniversalEnvelopingAlgebra.representation R P M p m) :=
    TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def R P M p m
  exact (TauCeti.BalancedExtension.tmul_smul u p (toEnvelopingModuleCarrier R P m)).symm.trans
    (congrArg (TauCeti.BalancedExtension.tmul _ u) hp)
/-- Lie-generator balancing $(u \cdot \iota(x)) \otimes m = u \otimes [x, m]$ for $x \in P$. -/
theorem parabolicVermaTmul_lie (u : UniversalEnvelopingAlgebra R L) (x : P) (m : M) :
    parabolicVermaTmul P (u * UniversalEnvelopingAlgebra.ι R (x : L)) m =
      parabolicVermaTmul P u ⁅x, m⁆ := by
  have hmap : TauCeti.UniversalEnvelopingAlgebra.map R P.incl (UniversalEnvelopingAlgebra.ι R x) =
      UniversalEnvelopingAlgebra.ι R (x : L) := TauCeti.UniversalEnvelopingAlgebra.map_ι R P.incl x
  rw [← hmap, parabolicVermaTmul_smul_map,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
/-- Simp-normal-form Lie-generator balancing in $M_P(M)$ using
`UniversalEnvelopingAlgebra.mkAlgHom`. -/
@[simp, grind =] theorem parabolicVermaTmul_lie' (u : UniversalEnvelopingAlgebra R L) (x : P)
    (m : M) : parabolicVermaTmul P
        (u * UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R (x : L))) m =
      parabolicVermaTmul P u ⁅x, m⁆ := by
  rw [← UniversalEnvelopingAlgebra.ι_apply]; exact parabolicVermaTmul_lie P u x m
/-- Lie $L$-action on pure tensors: $[g, u \otimes m] = (\iota(g) u) \otimes m$. -/
@[simp, grind =] theorem lie_parabolicVermaTmul (g : L) (u : UniversalEnvelopingAlgebra R L)
    (m : M) : ⁅g, parabolicVermaTmul P u m⁆ =
      parabolicVermaTmul P (UniversalEnvelopingAlgebra.ι R g * u) m := by
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket R L (ParabolicVermaModule P M),
    smul_parabolicVermaTmul]
/-- Base-ring $R$-linearity $u \otimes (r \cdot m) = r \cdot (u \otimes m)$ in $M_P(M)$. -/
theorem parabolicVermaTmul_scalar_smul (u : UniversalEnvelopingAlgebra R L) (r : R) (m : M) :
    parabolicVermaTmul P u (r • m) = r • parabolicVermaTmul P u m := by
  have hr : r • m = TauCeti.UniversalEnvelopingAlgebra.representation R P M
      (algebraMap R (UniversalEnvelopingAlgebra R P) r) m := by
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  rw [hr, ← parabolicVermaTmul_smul_map, AlgHom.commutes, ← Algebra.commutes]
  exact (smul_parabolicVermaTmul P
    (algebraMap R (UniversalEnvelopingAlgebra R L) r) u m).symm
/-- Induction principle on `PaperLib.LieSubalgebra.ParabolicVermaModule P M` by pure tensors and
addition. -/
@[elab_as_elim] theorem parabolicVerma_induction_on {C : ParabolicVermaModule P M → Prop}
    (z : ParabolicVermaModule P M)
    (tmul : ∀ (u : UniversalEnvelopingAlgebra R L) (m : M), C (parabolicVermaTmul P u m))
    (add : ∀ x y, C x → C y → C (x + y)) : C z :=
  TauCeti.BalancedExtension.induction_on z
    (fun u m ↦ tmul u ((toEnvelopingModuleCarrier R P).symm m)) add
/-- The canonical $P$-equivariant inclusion $m \mapsto 1 \otimes m$ into $M_P(M)$. -/
@[expose] noncomputable def parabolicVermaIncl : M →ₗ⁅R,P⁆ ParabolicVermaModule P M where
  toFun m := parabolicVermaTmul P 1 m
  map_add' m₁ m₂ := parabolicVermaTmul_add_right P 1 m₁ m₂
  map_smul' r m := parabolicVermaTmul_scalar_smul P 1 r m
  map_lie' {x m} := by
    change parabolicVermaTmul P 1 ⁅x, m⁆ = ⁅(x : L), parabolicVermaTmul P 1 m⁆
    rw [lie_parabolicVermaTmul, mul_one, ← one_mul (UniversalEnvelopingAlgebra.ι R (x : L)),
      parabolicVermaTmul_lie]
/-- Definitional formula for `PaperLib.LieSubalgebra.parabolicVermaIncl`. -/
theorem parabolicVermaIncl_def (m : M) :
    parabolicVermaIncl P m = parabolicVermaTmul P 1 m := rfl
/-- Additivity of `PaperLib.LieSubalgebra.parabolicVermaIncl`. -/
theorem parabolicVermaIncl_add (m₁ m₂ : M) :
    parabolicVermaIncl P (m₁ + m₂) = parabolicVermaIncl P m₁ + parabolicVermaIncl P m₂ :=
  map_add (parabolicVermaIncl P) m₁ m₂
/-- $R$-linearity of `PaperLib.LieSubalgebra.parabolicVermaIncl`. -/
theorem parabolicVermaIncl_smul (r : R) (m : M) :
    parabolicVermaIncl P (r • m) = r • parabolicVermaIncl P m :=
  map_smul (parabolicVermaIncl P) r m
/-- $P$-equivariance $[(x : L), \iota_P(m)] = \iota_P([x, m])$ for $x \in P$. -/
theorem parabolicVermaIncl_lie (x : P) (m : M) :
    ⁅(x : L), parabolicVermaIncl P m⁆ = parabolicVermaIncl P ⁅x, m⁆ :=
  ((parabolicVermaIncl P).map_lie x m).symm
section Restrict
variable {N : Type u₄} [AddCommGroup N] [Module R N] [LieRingModule L N]
/-- Restriction of $\varphi : M_P(M) \toₗ⁅R, L⁆ N$ along `parabolicVermaIncl`. -/
@[expose] noncomputable def parabolicVermaRestrict (φ : ParabolicVermaModule P M →ₗ⁅R,L⁆ N) :
    M →ₗ⁅R,P⁆ N where
  toLinearMap := φ.toLinearMap.comp (parabolicVermaIncl P).toLinearMap
  map_lie' {x m} := by
    change φ (parabolicVermaIncl P ⁅x, m⁆) = ⁅(x : L), φ (parabolicVermaIncl P m)⁆
    rw [← parabolicVermaIncl_lie, φ.map_lie]
/-- Evaluation of `PaperLib.LieSubalgebra.parabolicVermaRestrict` on $m \in M$. -/
@[simp, grind =] theorem parabolicVermaRestrict_apply (φ : ParabolicVermaModule P M →ₗ⁅R,L⁆ N)
    (m : M) : parabolicVermaRestrict P φ m = φ (parabolicVermaIncl P m) := rfl
end Restrict
section UniversalProperty
variable {N : Type u₄} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
private theorem representation_comp_map_incl :
    (TauCeti.UniversalEnvelopingAlgebra.representation R L N).comp
        (TauCeti.UniversalEnvelopingAlgebra.map R P.incl) =
      TauCeti.UniversalEnvelopingAlgebra.representation R P N := by
  apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x; apply LinearMap.ext; intro n
  simp only [AlgHom.coe_toLieHom, LieHom.comp_apply, AlgHom.comp_apply,
    TauCeti.UniversalEnvelopingAlgebra.map_ι,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, LieSubalgebra.coe_incl]; rfl
/-- Semilinear helper map underlying `PaperLib.LieSubalgebra.parabolicVermaLift`. -/
@[expose] noncomputable def parabolicVermaSemilinear (f : M →ₗ⁅R,P⁆ N) :
    EnvelopingModuleCarrier R P M →ₛₗ[(TauCeti.UniversalEnvelopingAlgebra.map R P.incl).toRingHom]
      EnvelopingModuleCarrier R L N where
  toFun m := toEnvelopingModuleCarrier R L (f ((toEnvelopingModuleCarrier R P).symm m))
  map_add' _ _ := by simp
  map_smul' p m := by
    have hp : p • m = toEnvelopingModuleCarrier R P
        (TauCeti.UniversalEnvelopingAlgebra.representation R P M p
          ((toEnvelopingModuleCarrier R P).symm m)) :=
      TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def R P M p _
    have hq : (TauCeti.UniversalEnvelopingAlgebra.map R P.incl).toRingHom p •
          toEnvelopingModuleCarrier R L (f ((toEnvelopingModuleCarrier R P).symm m)) =
        toEnvelopingModuleCarrier R L (TauCeti.UniversalEnvelopingAlgebra.representation R L N
          (TauCeti.UniversalEnvelopingAlgebra.map R P.incl p)
          (f ((toEnvelopingModuleCarrier R P).symm m))) :=
      TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def R L N _ _
    rw [hp, hq]; simp only [AddEquiv.symm_apply_apply]
    rw [TauCeti.UniversalEnvelopingAlgebra.map_representation R P M N f p,
      ← representation_comp_map_incl P, AlgHom.comp_apply]
/-- Universal lift extending $f : M \toₗ⁅R, P⁆ N$ to $M_P(M) \toₗ⁅R, L⁆ N$. -/
@[expose] noncomputable def parabolicVermaLift (f : M →ₗ⁅R,P⁆ N) :
    ParabolicVermaModule P M →ₗ⁅R,L⁆ N :=
  let φTgt : ParabolicVermaModule P M →ₗ⁅R,L⁆ EnvelopingModuleCarrier R L N :=
    (TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv (R := R) (L := L)
      (M := ParabolicVermaModule P M) (N := EnvelopingModuleCarrier R L N)
      (fun x z ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket R L
        (ParabolicVermaModule P M) x z).symm)
      (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul R L N)).symm
      (TauCeti.BalancedExtension.lift (parabolicVermaSemilinear P f))
  φTgt
/-- Evaluation of `PaperLib.LieSubalgebra.parabolicVermaLift f` on a pure tensor $u \otimes m$. -/
@[simp, grind =] theorem parabolicVermaLift_tmul (f : M →ₗ⁅R,P⁆ N)
    (u : UniversalEnvelopingAlgebra R L) (m : M) :
    parabolicVermaLift P f (parabolicVermaTmul P u m) =
      TauCeti.UniversalEnvelopingAlgebra.representation R L N u (f m) := by
  have hcoe := congr_fun (TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv_symm
    (R := R) (L := L) (M := ParabolicVermaModule P M) (N := EnvelopingModuleCarrier R L N)
    (fun x z ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket R L
      (ParabolicVermaModule P M) x z).symm)
    (TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul R L N)
    (TauCeti.BalancedExtension.lift (parabolicVermaSemilinear P f))) (parabolicVermaTmul P u m)
  exact hcoe.trans ((TauCeti.BalancedExtension.lift_tmul (parabolicVermaSemilinear P f) u
    (toEnvelopingModuleCarrier R P m)).trans
    (TauCeti.UniversalEnvelopingAlgebra.asModule_smul_def R L N u (f m)))
/-- Compatibility of `PaperLib.LieSubalgebra.parabolicVermaLift f` with `parabolicVermaIncl`. -/
@[simp, grind =] theorem parabolicVermaLift_incl (f : M →ₗ⁅R,P⁆ N) (m : M) :
    parabolicVermaLift P f (parabolicVermaIncl P m) = f m := by
  rw [parabolicVermaIncl_def, parabolicVermaLift_tmul, map_one, one_apply_eq_self]
/-- Extensionality for $L$-module homomorphisms out of
`PaperLib.LieSubalgebra.ParabolicVermaModule P M`. -/
theorem parabolicVerma_hom_ext {φ ψ : ParabolicVermaModule P M →ₗ⁅R,L⁆ N}
    (h : ∀ m : M, φ (parabolicVermaIncl P m) = ψ (parabolicVermaIncl P m)) : φ = ψ := by
  let hM : ∀ (x : L) (z : ParabolicVermaModule P M),
      UniversalEnvelopingAlgebra.ι R x • z = ⁅x, z⁆ :=
    fun x z ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket R L
      (ParabolicVermaModule P M) x z).symm
  let hN : ∀ (x : L) (n : EnvelopingModuleCarrier R L N),
      UniversalEnvelopingAlgebra.ι R x • n = ⁅x, n⁆ :=
    TauCeti.UniversalEnvelopingAlgebra.asModule_ι_smul R L N
  let φTgt : ParabolicVermaModule P M →ₗ⁅R,L⁆ EnvelopingModuleCarrier R L N := φ
  let ψTgt : ParabolicVermaModule P M →ₗ⁅R,L⁆ EnvelopingModuleCarrier R L N := ψ
  change φTgt = ψTgt
  refine (TauCeti.UniversalEnvelopingAlgebra.lieModuleHomEquiv hM hN).injective
    (TauCeti.BalancedExtension.hom_ext fun m ↦ ?_)
  exact (congr_fun (TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv hM hN φTgt) _).trans
    ((h ((toEnvelopingModuleCarrier R P).symm m)).trans
      (congr_fun (TauCeti.UniversalEnvelopingAlgebra.coe_lieModuleHomEquiv hM hN ψTgt) _).symm)
/-- **Frobenius reciprocity for induced Lie modules**: $P$-module homomorphisms $M \to N$
correspond $R$-linearly and bijectively to $L$-module homomorphisms $M_P(M) \to N$. -/
@[expose] noncomputable def parabolicVermaLiftEquiv :
    (M →ₗ⁅R,P⁆ N) ≃ₗ[R] (ParabolicVermaModule P M →ₗ⁅R,L⁆ N) where
  toFun := parabolicVermaLift P
  invFun := parabolicVermaRestrict P
  left_inv f := by ext m; simp
  right_inv φ := parabolicVerma_hom_ext P fun m ↦ by simp
  map_add' f₁ f₂ := parabolicVerma_hom_ext P fun m ↦ by simp
  map_smul' r f := parabolicVerma_hom_ext P fun m ↦ by simp
/-- Forward evaluation of `PaperLib.LieSubalgebra.parabolicVermaLiftEquiv`. -/
@[simp, grind =] theorem parabolicVermaLiftEquiv_apply (f : M →ₗ⁅R,P⁆ N) :
    parabolicVermaLiftEquiv P f = parabolicVermaLift P f := rfl
/-- Inverse evaluation of `PaperLib.LieSubalgebra.parabolicVermaLiftEquiv`. -/
@[simp, grind =] theorem parabolicVermaLiftEquiv_symm_apply
    (φ : ParabolicVermaModule P M →ₗ⁅R,L⁆ N) :
    (parabolicVermaLiftEquiv P).symm φ = parabolicVermaRestrict P φ := rfl
end UniversalProperty
end ParabolicVerma

section AmbientLieModule
variable {R : Type u} {L : Type v} {M : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
/-- When $M$ carries an ambient $L$-module structure, `parabolicVermaIncl P` is injective. -/
theorem parabolicVermaIncl_injective_of_lieModule (P : LieSubalgebra R L) :
    Function.Injective (parabolicVermaIncl P (M := M)) :=
  Function.LeftInverse.injective (parabolicVermaLift_incl P (LieModuleHom.id : M →ₗ⁅R,P⁆ M))
/-- Any parabolic Verma module induced from a nontrivial ambient $L$-module is nontrivial. -/
theorem nontrivial_parabolicVermaModule_of_lieModule (P : LieSubalgebra R L) [Nontrivial M] :
    Nontrivial (ParabolicVermaModule P M) :=
  (parabolicVermaIncl_injective_of_lieModule P (M := M)).nontrivial
variable (R L M) in
/-- Canonical $L$-module equivalence $\mathrm{U}(L) \otimes_{\mathrm{U}(\top)} M \simeq_L M$. -/
@[expose] noncomputable def parabolicVermaTopEquiv :
    ParabolicVermaModule (⊤ : LieSubalgebra R L) M ≃ₗ⁅R,L⁆ M :=
  let inclHom : M →ₗ⁅R,L⁆ ParabolicVermaModule (⊤ : LieSubalgebra R L) M :=
    { toLinearMap := (parabolicVermaIncl (⊤ : LieSubalgebra R L) (M := M)).toLinearMap
      map_lie' := fun {x m} ↦
        (parabolicVermaIncl_lie (⊤ : LieSubalgebra R L) ⟨x, trivial⟩ m).symm }
  let projHom : ParabolicVermaModule (⊤ : LieSubalgebra R L) M →ₗ⁅R,L⁆ M :=
    parabolicVermaLift (⊤ : LieSubalgebra R L) LieModuleHom.id
  { projHom with
    invFun := inclHom
    left_inv := fun z ↦ DFunLike.congr_fun
      (parabolicVerma_hom_ext (⊤ : LieSubalgebra R L) (φ := inclHom.comp projHom)
        (ψ := LieModuleHom.id) fun m ↦ by
          change inclHom (projHom (parabolicVermaIncl (⊤ : LieSubalgebra R L) m)) =
            parabolicVermaIncl (⊤ : LieSubalgebra R L) m
          rw [parabolicVermaLift_incl (⊤ : LieSubalgebra R L)]; rfl) z
    right_inv := fun m ↦ parabolicVermaLift_incl (⊤ : LieSubalgebra R L) LieModuleHom.id m }
/-- Forward evaluation of `PaperLib.LieSubalgebra.parabolicVermaTopEquiv` on the canonical
inclusion. -/
@[simp, grind =] theorem parabolicVermaTopEquiv_incl (m : M) :
    parabolicVermaTopEquiv R L M (parabolicVermaIncl (⊤ : LieSubalgebra R L) m) = m :=
  parabolicVermaLift_incl (⊤ : LieSubalgebra R L) LieModuleHom.id m
/-- Inverse evaluation of `PaperLib.LieSubalgebra.parabolicVermaTopEquiv` on $m \in M$. -/
@[simp, grind =] theorem parabolicVermaTopEquiv_symm_apply (m : M) :
    (parabolicVermaTopEquiv R L M).symm m = parabolicVermaIncl (⊤ : LieSubalgebra R L) m := rfl
/-- `ParabolicVermaModule P M` is nontrivial whenever the ambient $L$-module $M$ is nontrivial. -/
instance instNontrivialParabolicVermaModuleOfLieModule (P : LieSubalgebra R L) [Nontrivial M] :
    Nontrivial (ParabolicVermaModule P M) := nontrivial_parabolicVermaModule_of_lieModule P
end AmbientLieModule
end PaperLib.LieSubalgebra

namespace PaperLib.RepresentationTheory
/-- The standard Kronecker delta basis element $[Z_w] : I \to \mathbb{Z}$ on an index set $I$. -/
@[expose] noncomputable def steinbergCycleBasis {I : Type*} (w w' : I) : ℤ :=
  @ite ℤ (w = w') (Classical.propDecidable (w = w')) 1 0
/-- Definitional formula for `PaperLib.RepresentationTheory.steinbergCycleBasis`. -/
theorem steinbergCycleBasis_def {I : Type*} (w w' : I) :
    steinbergCycleBasis w w' = @ite ℤ (w = w') (Classical.propDecidable (w = w')) 1 0 := rfl
/-- Under `[DecidableEq I]`, `steinbergCycleBasis w w'` agrees with `if w = w' then 1 else 0`. -/
theorem steinbergCycleBasis_eq_ite {I : Type*} [DecidableEq I] (w w' : I) :
    steinbergCycleBasis w w' = if w = w' then 1 else 0 := by simp [steinbergCycleBasis]
/-- Diagonal value $[Z_w](w) = 1$ of the standard Steinberg cycle basis. -/
@[simp, grind =] theorem steinbergCycleBasis_self {I : Type*} (w : I) :
    steinbergCycleBasis w w = 1 := by simp [steinbergCycleBasis]
/-- Off-diagonal vanishing $[Z_w](w') = 0$ for $w \ne w'$. -/
@[simp, grind =] theorem steinbergCycleBasis_of_ne {I : Type*} {w w' : I} (hne : w ≠ w') :
    steinbergCycleBasis w w' = 0 := by simp [steinbergCycleBasis, hne]
/-- Every entry of `steinbergCycleBasis` is nonnegative. -/
theorem steinbergCycleBasis_nonneg {I : Type*} (w w' : I) : 0 ≤ steinbergCycleBasis w w' := by
  by_cases h : w = w' <;> simp [h]

section Unitriangular
/-- Poset-unitriangular kernel ($M(w, w) = 1$ and $M(w, w') = 0$ whenever $w' \not\le w$). -/
@[expose] def IsPosetUnitriangular {I : Type*} [PartialOrder I] (M : I → I → ℤ) : Prop :=
  (∀ w : I, M w w = 1) ∧ ∀ w w' : I, ¬ w' ≤ w → M w w' = 0
/-- Definitional unfolding of `PaperLib.RepresentationTheory.IsPosetUnitriangular`. -/
theorem isPosetUnitriangular_def {I : Type*} [PartialOrder I] (M : I → I → ℤ) :
    IsPosetUnitriangular M = ((∀ w : I, M w w = 1) ∧ ∀ w w' : I, ¬ w' ≤ w → M w w' = 0) := rfl
/-- Characterization of `PaperLib.RepresentationTheory.IsPosetUnitriangular`. -/
theorem isPosetUnitriangular_iff {I : Type*} [PartialOrder I] {M : I → I → ℤ} :
    IsPosetUnitriangular M ↔ (∀ w : I, M w w = 1) ∧ ∀ w w' : I, ¬ w' ≤ w → M w w' = 0 := Iff.rfl
private theorem conv_eq_sum_of_interval {I : Type*} [PartialOrder I] [Fintype I]
    {b a : I → I → ℤ} (hb : IsPosetUnitriangular b) (ha : IsPosetUnitriangular a) (w w' : I)
    (s : Finset I) (hs : ∀ u : I, w' ≤ u → u ≤ w → u ∉ s → b w u * a u w' = 0) :
    (∑ u : I, b w u * a u w') = ∑ u ∈ s, b w u * a u w' := by
  symm; refine Finset.sum_subset (Finset.subset_univ s) fun u _ hnot ↦ ?_
  by_cases huw : u ≤ w
  · by_cases hw'u : w' ≤ u
    · exact hs u hw'u huw hnot
    · rw [ha.2 u w' hw'u, mul_zero]
  · rw [hb.2 w u huw, zero_mul]
namespace IsPosetUnitriangular
variable {I : Type*} [PartialOrder I] {M b a : I → I → ℤ}
/-- Diagonal normalization $M(w, w) = 1$ for a poset-unitriangular kernel. -/
theorem diag_eq_one (hM : IsPosetUnitriangular M) (w : I) : M w w = 1 := hM.1 w
/-- Off-cone vanishing $M(w, w') = 0$ for $w' \not\le w$ in a poset-unitriangular kernel. -/
theorem eq_zero_of_not_le (hM : IsPosetUnitriangular M) {w w' : I} (hnot : ¬ w' ≤ w) :
    M w w' = 0 := hM.2 w w' hnot
/-- Finite matrix convolution `(w, w') ↦ ∑ u, b w u * a u w'` preserves poset-unitriangularity. -/
theorem conv [Fintype I] (hb : IsPosetUnitriangular b) (ha : IsPosetUnitriangular a) :
    IsPosetUnitriangular (fun w w' : I ↦ ∑ u : I, b w u * a u w') := by
  classical
  refine ⟨fun w ↦ ?_, fun w w' hnot ↦ ?_⟩
  · dsimp only
    rw [conv_eq_sum_of_interval hb ha w w {w} fun u hwu huw hmem ↦
      False.elim (hmem (Finset.mem_singleton.mpr (le_antisymm huw hwu))),
      Finset.sum_singleton, hb.diag_eq_one w, ha.diag_eq_one w, mul_one]
  · dsimp only; refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases huw : u ≤ w
    · rw [ha.eq_zero_of_not_le (fun hw'u ↦ hnot (le_trans hw'u huw)), mul_zero]
    · rw [hb.eq_zero_of_not_le huw, zero_mul]
end IsPosetUnitriangular
/-- The Kronecker delta kernel `steinbergCycleBasis` is poset-unitriangular. -/
theorem isPosetUnitriangular_steinbergCycleBasis {I : Type*} [PartialOrder I] :
    IsPosetUnitriangular (steinbergCycleBasis (I := I)) :=
  ⟨steinbergCycleBasis_self, fun _ _ hnot ↦ steinbergCycleBasis_of_ne (fun h ↦ hnot (h ▸ le_rfl))⟩
/-- A poset-unitriangular integer kernel with nonnegative entries. -/
@[expose] def IsNonnegPosetUnitriangular {I : Type*} [PartialOrder I] (M : I → I → ℤ) : Prop :=
  IsPosetUnitriangular M ∧ ∀ w w' : I, 0 ≤ M w w'
/-- Definitional unfolding of `PaperLib.RepresentationTheory.IsNonnegPosetUnitriangular`. -/
theorem isNonnegPosetUnitriangular_def {I : Type*} [PartialOrder I] (M : I → I → ℤ) :
    IsNonnegPosetUnitriangular M = (IsPosetUnitriangular M ∧ ∀ w w' : I, 0 ≤ M w w') := rfl
/-- Characterization of `PaperLib.RepresentationTheory.IsNonnegPosetUnitriangular`. -/
theorem isNonnegPosetUnitriangular_iff {I : Type*} [PartialOrder I]
    {M : I → I → ℤ} :
    IsNonnegPosetUnitriangular M ↔ IsPosetUnitriangular M ∧ ∀ w w' : I, 0 ≤ M w w' := Iff.rfl
namespace IsNonnegPosetUnitriangular
variable {I : Type*} [PartialOrder I] {M b a : I → I → ℤ}
/-- Underlying poset-unitriangularity of a nonnegative poset-unitriangular kernel. -/
theorem isPosetUnitriangular (hM : IsNonnegPosetUnitriangular M) : IsPosetUnitriangular M := hM.1
/-- Diagonal normalization $M(w, w) = 1$ for a nonnegative poset-unitriangular kernel. -/
theorem diag_eq_one (hM : IsNonnegPosetUnitriangular M) (w : I) : M w w = 1 := hM.1.diag_eq_one w
/-- Entrywise nonnegativity $0 \le M(w, w')$ of a nonnegative poset-unitriangular kernel. -/
theorem nonneg (hM : IsNonnegPosetUnitriangular M) (w w' : I) : 0 ≤ M w w' := hM.2 w w'
/-- Finite matrix convolution preserves
`PaperLib.RepresentationTheory.IsNonnegPosetUnitriangular`. -/
theorem conv [Fintype I] (hb : IsNonnegPosetUnitriangular b) (ha : IsNonnegPosetUnitriangular a) :
    IsNonnegPosetUnitriangular (fun w w' : I ↦ ∑ u : I, b w u * a u w') :=
  ⟨hb.1.conv ha.1, fun w w' ↦
    Finset.sum_nonneg fun u _ ↦ Int.mul_nonneg (hb.nonneg w u) (ha.nonneg u w')⟩
/-- Left factor lower bound $b(w, w') \le \sum_u b(w, u) a(u, w')$. -/
theorem le_conv_left [Fintype I] (hb : IsNonnegPosetUnitriangular b)
    (ha : IsNonnegPosetUnitriangular a) (w w' : I) : b w w' ≤ ∑ u : I, b w u * a u w' := by
  rw [show b w w' = b w w' * a w' w' by rw [ha.diag_eq_one w', mul_one]]
  exact Finset.single_le_sum
    (fun u _ ↦ Int.mul_nonneg (hb.nonneg w u) (ha.nonneg u w')) (Finset.mem_univ w')
/-- Right factor lower bound $a(w, w') \le \sum_u b(w, u) a(u, w')$. -/
theorem le_conv_right [Fintype I] (hb : IsNonnegPosetUnitriangular b)
    (ha : IsNonnegPosetUnitriangular a) (w w' : I) : a w w' ≤ ∑ u : I, b w u * a u w' := by
  rw [show a w w' = b w w * a w w' by rw [hb.diag_eq_one w, one_mul]]
  exact Finset.single_le_sum
    (fun u _ ↦ Int.mul_nonneg (hb.nonneg w u) (ha.nonneg u w')) (Finset.mem_univ w)
end IsNonnegPosetUnitriangular
/-- The Kronecker delta kernel `steinbergCycleBasis` is nonnegative poset-unitriangular. -/
theorem isNonnegPosetUnitriangular_steinbergCycleBasis {I : Type*} [PartialOrder I] :
    IsNonnegPosetUnitriangular (steinbergCycleBasis (I := I)) :=
  ⟨isPosetUnitriangular_steinbergCycleBasis, steinbergCycleBasis_nonneg⟩
end Unitriangular

section WeightedTmul
variable {I Up Ug : Type*} [Ring Up] [Ring Ug] (φ : Up →+* Ug)
  {LP : I → Type*} [∀ w', AddCommGroup (LP w')] [∀ w', Module Up (LP w')]
/-- Multiplicity-weighted balanced tensor family $b(w, w') \cdot (u(w') \otimes v(w'))$. -/
@[expose] def bggWeightedTmul (b : I → I → ℤ) (u : I → Ug) (v : ∀ w', LP w') (w w' : I) :
    TauCeti.BalancedExtension φ (LP w') := b w w' • TauCeti.BalancedExtension.tmul φ (u w') (v w')
/-- Definitional function formula for `PaperLib.RepresentationTheory.bggWeightedTmul`. -/
theorem bggWeightedTmul_def (b : I → I → ℤ) (u : I → Ug) (v : ∀ w', LP w') :
    bggWeightedTmul φ b u v =
      fun w w' ↦ b w w' • TauCeti.BalancedExtension.tmul φ (u w') (v w') := rfl
/-- Pointwise evaluation of `PaperLib.RepresentationTheory.bggWeightedTmul`. -/
@[simp, grind =] theorem bggWeightedTmul_apply (b : I → I → ℤ) (u : I → Ug) (v : ∀ w', LP w')
    (w w' : I) : bggWeightedTmul φ b u v w w' =
      b w w' • TauCeti.BalancedExtension.tmul φ (u w') (v w') := rfl
/-- Left `Ug`-equivariance of `PaperLib.RepresentationTheory.bggWeightedTmul`. -/
theorem smul_bggWeightedTmul (b : I → I → ℤ) (g : Ug) (u : I → Ug) (v : ∀ w', LP w') (w w' : I) :
    g • bggWeightedTmul φ b u v w w' =
      bggWeightedTmul φ b (fun x ↦ g * u x) v w w' := by simp [smul_comm]
/-- Diagonal normalization of `PaperLib.RepresentationTheory.bggWeightedTmul` for
poset-unitriangular $b$. -/
theorem bggWeightedTmul_diag [PartialOrder I] {b : I → I → ℤ} (hb : IsPosetUnitriangular b)
    (u : I → Ug) (v : ∀ w', LP w') (w : I) :
    bggWeightedTmul φ b u v w w = TauCeti.BalancedExtension.tmul φ (u w) (v w) := by
  simp [hb.diag_eq_one w]
/-- Off-cone vanishing of `PaperLib.RepresentationTheory.bggWeightedTmul` when $w' \not\le w$. -/
theorem bggWeightedTmul_eq_zero_of_not_le [PartialOrder I] {b : I → I → ℤ}
    (hb : IsPosetUnitriangular b) (u : I → Ug) (v : ∀ w', LP w') {w w' : I} (hnot : ¬ w' ≤ w) :
    bggWeightedTmul φ b u v w w' = 0 := by simp [hb.eq_zero_of_not_le hnot]
end WeightedTmul

section CycleSpecialization
/-- Characteristic cycle specialization $(b, a, c, c')$ on a finite poset $I$: $b, a$ are
nonnegative poset-unitriangular, $c = b \cdot a$, and $c'$ is poset-unitriangular with
$c \le c'$ and $0 < c' \iff 0 < c$. -/
@[expose] def IsCharacteristicCycleSpecialization {I : Type*} [PartialOrder I] [Fintype I]
    (b a c c' : I → I → ℤ) : Prop :=
  IsNonnegPosetUnitriangular b ∧ IsNonnegPosetUnitriangular a ∧
    (∀ w w' : I, c w w' = ∑ u : I, b w u * a u w') ∧ IsPosetUnitriangular c' ∧
    (∀ w w' : I, c w w' ≤ c' w w') ∧ ∀ w w' : I, 0 < c' w w' ↔ 0 < c w w'
/-- Definitional unfolding of
`PaperLib.RepresentationTheory.IsCharacteristicCycleSpecialization`. -/
theorem isCharacteristicCycleSpecialization_def {I : Type*} [PartialOrder I] [Fintype I]
    (b a c c' : I → I → ℤ) : IsCharacteristicCycleSpecialization b a c c' =
      (IsNonnegPosetUnitriangular b ∧ IsNonnegPosetUnitriangular a ∧
        (∀ w w' : I, c w w' = ∑ u : I, b w u * a u w') ∧ IsPosetUnitriangular c' ∧
        (∀ w w' : I, c w w' ≤ c' w w') ∧ ∀ w w' : I, 0 < c' w w' ↔ 0 < c w w') := rfl
/-- Characterization of `PaperLib.RepresentationTheory.IsCharacteristicCycleSpecialization`. -/
theorem isCharacteristicCycleSpecialization_iff {I : Type*} [PartialOrder I]
    [Fintype I] {b a c c' : I → I → ℤ} : IsCharacteristicCycleSpecialization b a c c' ↔
      IsNonnegPosetUnitriangular b ∧ IsNonnegPosetUnitriangular a ∧
        (∀ w w' : I, c w w' = ∑ u : I, b w u * a u w') ∧ IsPosetUnitriangular c' ∧
        (∀ w w' : I, c w w' ≤ c' w w') ∧ ∀ w w' : I, 0 < c' w w' ↔ 0 < c w w' := Iff.rfl
namespace IsCharacteristicCycleSpecialization
variable {I : Type*} [PartialOrder I] [Fintype I] {b a c c' : I → I → ℤ}
/-- Nonnegative poset-unitriangularity of the Verma multiplicity matrix $b$. -/
theorem bgg_nonnegUnitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsNonnegPosetUnitriangular b := h.1
/-- Poset-unitriangularity of the Verma multiplicity matrix $b$. -/
theorem bgg_unitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsPosetUnitriangular b := h.1.1
/-- Nonnegative poset-unitriangularity of the simple characteristic cycle matrix $a$. -/
theorem char_nonnegUnitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsNonnegPosetUnitriangular a := h.2.1
/-- Poset-unitriangularity of the simple characteristic cycle matrix $a$. -/
theorem char_unitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsPosetUnitriangular a := h.2.1.1
/-- Incidence convolution formula $c(w, w') = \sum_u b(w, u) a(u, w')$. -/
theorem verma_eq_sum (h : IsCharacteristicCycleSpecialization b a c c') (w w' : I) :
    c w w' = ∑ u : I, b w u * a u w' := h.2.2.1 w w'
/-- Poset-unitriangularity of the irreducible component cycle matrix $c'$. -/
theorem component_unitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsPosetUnitriangular c' := h.2.2.2.1
/-- Specialization comparison bound $c(w, w') \le c'(w, w')$. -/
theorem verma_le_component (h : IsCharacteristicCycleSpecialization b a c c') (w w' : I) :
    c w w' ≤ c' w w' := h.2.2.2.2.1 w w'
/-- Exact support equivalence $0 < c'(w, w') \iff 0 < c(w, w')$. -/
theorem component_pos_iff (h : IsCharacteristicCycleSpecialization b a c c') (w w' : I) :
    0 < c' w w' ↔ 0 < c w w' := h.2.2.2.2.2 w w'
/-- The specialized Verma cycle matrix $c = b \cdot a$ is nonnegative poset-unitriangular. -/
theorem verma_nonnegUnitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsNonnegPosetUnitriangular c := by
  have hc : c = fun w w' : I ↦ ∑ u : I, b w u * a u w' :=
    funext fun w ↦ funext fun w' ↦ h.verma_eq_sum w w'
  rw [hc]; exact h.bgg_nonnegUnitriangular.conv h.char_nonnegUnitriangular
/-- Poset-unitriangularity of the specialized Verma cycle matrix $c$. -/
theorem verma_unitriangular (h : IsCharacteristicCycleSpecialization b a c c') :
    IsPosetUnitriangular c := h.verma_nonnegUnitriangular.isPosetUnitriangular
/-- Lower bound $b(w, w') \le c(w, w')$ from the $u = w'$ term of $c = b \cdot a$. -/
theorem bgg_le_verma (h : IsCharacteristicCycleSpecialization b a c c') (w w' : I) :
    b w w' ≤ c w w' :=
  h.verma_eq_sum w w' ▸ h.bgg_nonnegUnitriangular.le_conv_left h.char_nonnegUnitriangular w w'
/-- Lower bound $a(w, w') \le c(w, w')$ from the $u = w$ term of $c = b \cdot a$. -/
theorem char_le_verma (h : IsCharacteristicCycleSpecialization b a c c') (w w' : I) :
    a w w' ≤ c w w' :=
  h.verma_eq_sum w w' ▸ h.bgg_nonnegUnitriangular.le_conv_right h.char_nonnegUnitriangular w w'
/-- Nonnegativity $0 \le c'(w, w')$ deduced from $0 \le c(w, w') \le c'(w, w')$. -/
theorem component_nonneg (h : IsCharacteristicCycleSpecialization b a c c') (w w' : I) :
    0 ≤ c' w w' := le_trans (h.verma_nonnegUnitriangular.nonneg w w') (h.verma_le_component w w')
/-- Positivity $0 < a(w, w')$ forces positivity $0 < c'(w, w')$ of the component multiplicity. -/
theorem component_pos_of_char_pos (h : IsCharacteristicCycleSpecialization b a c c') {w w' : I}
    (ha : 0 < a w w') : 0 < c' w w' :=
  (h.component_pos_iff w w').mpr (lt_of_lt_of_le ha (h.char_le_verma w w'))
end IsCharacteristicCycleSpecialization
end CycleSpecialization

section CycleExpansion
/-- The cycle expansion $w \mapsto \sum_{u \in I} M(w, u) [Z_u]$ in $I \to \mathbb{Z}$. -/
@[expose] noncomputable def cycleExpansion {I : Type*} [Fintype I] (M : I → I → ℤ) (w : I) :
    I → ℤ :=
  fun w' ↦ ∑ u : I, M w u * steinbergCycleBasis u w'
/-- Definitional formula for `PaperLib.RepresentationTheory.cycleExpansion`. -/
theorem cycleExpansion_def {I : Type*} [Fintype I] (M : I → I → ℤ) (w : I) :
    cycleExpansion M w = fun w' ↦ ∑ u : I, M w u * steinbergCycleBasis u w' := rfl
/-- Evaluating `cycleExpansion M w` at $w'$ recovers the matrix entry $M(w, w')$. -/
@[simp, grind =] theorem cycleExpansion_apply {I : Type*} [Fintype I] (M : I → I → ℤ) (w w' : I) :
    cycleExpansion M w w' = M w w' := by
  rw [cycleExpansion, Finset.sum_eq_single w' (fun u _ h ↦ by simp [h])
    (fun h ↦ (h (Finset.mem_univ w')).elim)]; simp
/-- Convolution expansion $\mathcal{C}_{b * a}(w) = \sum_{u \in I} b(w, u) \cdot \mathcal{C}_a(u)$
in $I \to \mathbb{Z}$ for arbitrary integer matrices $b, a : I \to I \to \mathbb{Z}$. -/
theorem cycleExpansion_conv {I : Type*} [Fintype I] (b a : I → I → ℤ) (w : I) :
    cycleExpansion (fun w₁ w₂ ↦ ∑ u : I, b w₁ u * a u w₂) w =
      ∑ u : I, b w u • cycleExpansion a u := by
  ext w'; simp [Finset.sum_apply]
/-- Expansion of `cycleExpansion c w` in $I \to \mathbb{Z}$ for a specialization system. -/
theorem cycleExpansion_vermaCycle_eq_sum {I : Type*} [PartialOrder I] [Fintype I]
    {b a c c' : I → I → ℤ} (h : IsCharacteristicCycleSpecialization b a c c') (w : I) :
    cycleExpansion c w = ∑ u : I, b w u • cycleExpansion a u := by
  have hc : c = fun w₁ w₂ : I ↦ ∑ u : I, b w₁ u * a u w₂ :=
    funext fun w₁ ↦ funext fun w₂ ↦ h.verma_eq_sum w₁ w₂
  rw [hc, cycleExpansion_conv]
/-- Any $\mathbb{Z}$-linear relation $\sum_{w \in I} \alpha(w) M(w, w') = 0$ against a
poset-unitriangular kernel $M$ on a finite poset $I$ has $\alpha = 0$. -/
theorem eq_zero_of_isPosetUnitriangular_sum_eq_zero {I : Type*} [PartialOrder I] [Fintype I]
    {M : I → I → ℤ} (hM : IsPosetUnitriangular M) {coeff : I → ℤ}
    (hsum : ∀ w' : I, (∑ w : I, coeff w * M w w') = 0) : ∀ w : I, coeff w = 0 := by
  classical
  intro w; by_contra hne
  rcases Finset.exists_maximal (s := Finset.univ.filter fun u : I ↦ coeff u ≠ 0)
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩⟩ with ⟨m, hm_mem, hm_max⟩
  rw [Finset.mem_filter] at hm_mem; have hval := hsum m
  rw [Finset.sum_eq_single m (fun u _ hu_ne ↦ by
      by_cases hmu : m ≤ u
      · have hu_zero : coeff u = 0 := by
          by_contra hu_ne_zero
          exact not_le_of_gt (lt_of_le_of_ne hmu hu_ne.symm)
            (hm_max (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ne_zero⟩) hmu)
        rw [hu_zero, zero_mul]
      · rw [hM.eq_zero_of_not_le hmu, mul_zero])
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ m))), hM.diag_eq_one m, mul_one] at hval
  exact hm_mem.2 hval
/-- `PaperLib.RepresentationTheory.cycleExpansion M` is $\mathbb{Z}$-linearly independent for any
poset-unitriangular kernel $M$ over a finite poset $I$. -/
theorem linearIndependent_cycleExpansion_of_isPosetUnitriangular {I : Type*}
    [PartialOrder I] [Fintype I] {M : I → I → ℤ} (hM : IsPosetUnitriangular M) :
    LinearIndependent ℤ (cycleExpansion M) := by
  rw [Fintype.linearIndependent_iff]; intro coeff hcomb
  exact eq_zero_of_isPosetUnitriangular_sum_eq_zero hM fun w' ↦ by
    simpa [Finset.sum_apply] using congr_fun hcomb w'
section SpecializationBasis
variable {I : Type*} [PartialOrder I] [Fintype I] {b a c c' : I → I → ℤ}
/-- $\mathbb{Z}$-linear independence of `cycleExpansion b`. -/
theorem IsCharacteristicCycleSpecialization.linearIndependent_bggCycle
    (h : IsCharacteristicCycleSpecialization b a c c') : LinearIndependent ℤ (cycleExpansion b) :=
  linearIndependent_cycleExpansion_of_isPosetUnitriangular h.bgg_unitriangular
/-- $\mathbb{Z}$-linear independence of the simple characteristic cycles `cycleExpansion a`. -/
theorem IsCharacteristicCycleSpecialization.linearIndependent_charCycle
    (h : IsCharacteristicCycleSpecialization b a c c') : LinearIndependent ℤ (cycleExpansion a) :=
  linearIndependent_cycleExpansion_of_isPosetUnitriangular h.char_unitriangular
/-- $\mathbb{Z}$-linear independence of the specialized Verma cycles `cycleExpansion c`. -/
theorem IsCharacteristicCycleSpecialization.linearIndependent_vermaCycle
    (h : IsCharacteristicCycleSpecialization b a c c') : LinearIndependent ℤ (cycleExpansion c) :=
  linearIndependent_cycleExpansion_of_isPosetUnitriangular h.verma_unitriangular
/-- $\mathbb{Z}$-linear independence of the irreducible component cycles `cycleExpansion c'`. -/
theorem IsCharacteristicCycleSpecialization.linearIndependent_componentCycle
    (h : IsCharacteristicCycleSpecialization b a c c') : LinearIndependent ℤ (cycleExpansion c') :=
  linearIndependent_cycleExpansion_of_isPosetUnitriangular h.component_unitriangular
end SpecializationBasis
end CycleExpansion

section ParabolicBGGResolution
variable {I : Type*} [PartialOrder I] [Fintype I]
/-- The open Bruhat interval $(w', w) = \{u \in I \mid w' < u < w\}$ in a finite poset $I$. -/
@[expose] noncomputable def openBruhatInterval (w' w : I) : Finset I :=
  @Finset.filter I (fun u ↦ w' < u ∧ u < w) (fun _ ↦ Classical.propDecidable _) Finset.univ
/-- Definitional filter formula for `PaperLib.RepresentationTheory.openBruhatInterval`. -/
theorem openBruhatInterval_def (w' w : I) : openBruhatInterval w' w =
    @Finset.filter I (fun u ↦ w' < u ∧ u < w) (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl
/-- Membership characterization for `PaperLib.RepresentationTheory.openBruhatInterval`. -/
@[simp, grind =] theorem mem_openBruhatInterval_iff {u w' w : I} :
    u ∈ openBruhatInterval w' w ↔ w' < u ∧ u < w :=
  (@Finset.mem_filter I (fun x ↦ w' < x ∧ x < w) (fun _ ↦ Classical.propDecidable _)
    Finset.univ u).trans (and_iff_right (Finset.mem_univ u))
/-- Open parabolic Bruhat interval $(w', w)_{I_{\max}} = \{u \in (w', w) \mid u \in I_{\max}\}$. -/
@[expose] noncomputable def openParabolicBruhatInterval (maxReps : Finset I) (w' w : I) :
    Finset I :=
  @Finset.filter I (fun u ↦ u ∈ maxReps) (fun _ ↦ Classical.propDecidable _)
    (openBruhatInterval w' w)
/-- Definitional filter formula for `PaperLib.RepresentationTheory.openParabolicBruhatInterval`. -/
theorem openParabolicBruhatInterval_def (maxReps : Finset I) (w' w : I) :
    openParabolicBruhatInterval maxReps w' w = @Finset.filter I (fun u ↦ u ∈ maxReps)
      (fun _ ↦ Classical.propDecidable _) (openBruhatInterval w' w) := rfl
/-- Membership characterization for `PaperLib.RepresentationTheory.openParabolicBruhatInterval`. -/
@[simp, grind =] theorem mem_openParabolicBruhatInterval_iff {maxReps : Finset I} {u w' w : I} :
    u ∈ openParabolicBruhatInterval maxReps w' w ↔ (w' < u ∧ u < w) ∧ u ∈ maxReps :=
  (@Finset.mem_filter I (fun x ↦ x ∈ maxReps) (fun _ ↦ Classical.propDecidable _)
    (openBruhatInterval w' w) u).trans (and_congr_left' mem_openBruhatInterval_iff)
/-- Non-maximal midpoint count $|(w', w) \setminus I_{\max}| = 2 - |(w', w)_{I_{\max}}|$. -/
theorem card_openBruhatInterval_sdiff_eq_two_sub [DecidableEq I] (maxReps : Finset I) {w' w : I}
    (hdiam : (openBruhatInterval w' w).card = 2) :
    (openBruhatInterval w' w \ maxReps).card =
      2 - (openParabolicBruhatInterval maxReps w' w).card := by
  have hinter : openBruhatInterval w' w ∩ maxReps = openParabolicBruhatInterval maxReps w' w := by
    ext u; simp
  have hadd := Finset.card_sdiff_add_card_inter (openBruhatInterval w' w) maxReps
  rw [hinter, hdiam] at hadd; omega
/-- Downward non-maximal reflections $u \notin I_{\max}$ of length $\lg(w) - 1$ above $w'$. -/
@[expose] noncomputable def downwardNonMaxReflections (maxReps : Finset I) (lg : I → ℕ)
    (w w' : I) : Finset I :=
  @Finset.filter I (fun u ↦ u < w ∧ lg u + 1 = lg w ∧ u ∉ maxReps ∧ w' ≤ u)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
/-- Definitional filter formula for `PaperLib.RepresentationTheory.downwardNonMaxReflections`. -/
theorem downwardNonMaxReflections_def (maxReps : Finset I) (lg : I → ℕ) (w w' : I) :
    downwardNonMaxReflections maxReps lg w w' =
      @Finset.filter I (fun u ↦ u < w ∧ lg u + 1 = lg w ∧ u ∉ maxReps ∧ w' ≤ u)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl
/-- Membership characterization for `PaperLib.RepresentationTheory.downwardNonMaxReflections`. -/
@[grind =] theorem mem_downwardNonMaxReflections_iff {maxReps : Finset I} {lg : I → ℕ}
    {u w w' : I} : u ∈ downwardNonMaxReflections maxReps lg w w' ↔
      u < w ∧ lg u + 1 = lg w ∧ u ∉ maxReps ∧ w' ≤ u :=
  (@Finset.mem_filter I (fun x ↦ x < w ∧ lg x + 1 = lg w ∧ x ∉ maxReps ∧ w' ≤ x)
    (fun _ ↦ Classical.propDecidable _) Finset.univ u).trans (and_iff_right (Finset.mem_univ u))
/-- When $w' \in I_{\max}$ and $\lg(w) = \lg(w') + 1$ for strictly monotone $\lg$,
`downwardNonMaxReflections maxReps lg w w'` is empty. -/
theorem downwardNonMaxReflections_eq_empty_of_codim_one {maxReps : Finset I} {lg : I → ℕ}
    (hmono : StrictMono lg) {w w' : I} (hw' : w' ∈ maxReps) (hlen : lg w = lg w' + 1) :
    downwardNonMaxReflections maxReps lg w w' = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
  rcases mem_downwardNonMaxReflections_iff.mp hu with ⟨_, hlg_u, hu_not_max, hw'u⟩
  rcases eq_or_lt_of_le hw'u with rfl | hlt
  · exact hu_not_max hw'
  · have hlt_lg := hmono hlt; omega
/-- Canonical parabolic Verma multiplicity kernel $b^{\mathrm{BGG}}(w, w')$ at codimension
$\le 2$ over $(I_{\max}, \lg)$. -/
@[expose] noncomputable def parabolicBGGResolutionMult (maxReps : Finset I) (lg : I → ℕ)
    (w w' : I) : ℤ :=
  @ite ℤ (w = w') (Classical.propDecidable _) 1
    (@ite ℤ (w' < w ∧ lg w = lg w' + 1) (Classical.propDecidable _)
      (1 - ((downwardNonMaxReflections maxReps lg w w').card : ℤ))
      (@ite ℤ (w' < w ∧ lg w = lg w' + 2 ∧ (openBruhatInterval w' w).card = 2 ∧
          (openParabolicBruhatInterval maxReps w' w).Nonempty) (Classical.propDecidable _)
        (1 - (2 - ((openParabolicBruhatInterval maxReps w' w).card : ℤ))) 0))
/-- Definitional piecewise formula for
`PaperLib.RepresentationTheory.parabolicBGGResolutionMult`. -/
theorem parabolicBGGResolutionMult_def (maxReps : Finset I) (lg : I → ℕ) (w w' : I) :
    parabolicBGGResolutionMult maxReps lg w w' = @ite ℤ (w = w') (Classical.propDecidable _) 1
      (@ite ℤ (w' < w ∧ lg w = lg w' + 1) (Classical.propDecidable _)
        (1 - ((downwardNonMaxReflections maxReps lg w w').card : ℤ))
        (@ite ℤ (w' < w ∧ lg w = lg w' + 2 ∧ (openBruhatInterval w' w).card = 2 ∧
            (openParabolicBruhatInterval maxReps w' w).Nonempty) (Classical.propDecidable _)
          (1 - (2 - ((openParabolicBruhatInterval maxReps w' w).card : ℤ))) 0)) := rfl
/-- Diagonal normalization $b^{\mathrm{BGG}}(w, w) = 1$. -/
@[simp, grind =] theorem parabolicBGGResolutionMult_self (maxReps : Finset I) (lg : I → ℕ) (w : I) :
    parabolicBGGResolutionMult maxReps lg w w = 1 := by simp [parabolicBGGResolutionMult]
/-- Off-cone vanishing $b^{\mathrm{BGG}}(w, w') = 0$ whenever $w' \not\le w$. -/
theorem parabolicBGGResolutionMult_of_not_le (maxReps : Finset I) (lg : I → ℕ) {w w' : I}
    (hnot : ¬ w' ≤ w) : parabolicBGGResolutionMult maxReps lg w w' = 0 := by
  simp [parabolicBGGResolutionMult, show w ≠ w' from fun h ↦ hnot (h ▸ le_rfl),
    show ¬ w' < w from fun h ↦ hnot (le_of_lt h)]
/-- `PaperLib.RepresentationTheory.parabolicBGGResolutionMult` is poset-unitriangular. -/
theorem isPosetUnitriangular_parabolicBGGResolutionMult (maxReps : Finset I) (lg : I → ℕ) :
    IsPosetUnitriangular (parabolicBGGResolutionMult maxReps lg) :=
  ⟨parabolicBGGResolutionMult_self maxReps lg, fun _ _ ↦
    parabolicBGGResolutionMult_of_not_le maxReps lg⟩
/-- Parabolic BGG resolution alternating-sum relations at codimension $1$ and $2$. -/
@[expose] def SatisfiesParabolicBGGResolution (maxReps : Finset I) (lg : I → ℕ)
    (b : I → I → ℤ) : Prop :=
  (∀ w w' : I, w' ∈ maxReps → w' < w → lg w = lg w' + 1 →
      b w w' = 1 - ((downwardNonMaxReflections maxReps lg w w').card : ℤ)) ∧
    (∀ w w' : I, w' ∈ maxReps → w ∈ maxReps → w' < w → lg w = lg w' + 2 →
      (openBruhatInterval w' w).card = 2 →
      (openParabolicBruhatInterval maxReps w' w).Nonempty →
      b w w' = 1 - (2 - ((openParabolicBruhatInterval maxReps w' w).card : ℤ)))
/-- Definitional unfolding of `PaperLib.RepresentationTheory.SatisfiesParabolicBGGResolution`. -/
theorem satisfiesParabolicBGGResolution_def (maxReps : Finset I) (lg : I → ℕ) (b : I → I → ℤ) :
    SatisfiesParabolicBGGResolution maxReps lg b =
      ((∀ w w' : I, w' ∈ maxReps → w' < w → lg w = lg w' + 1 →
          b w w' = 1 - ((downwardNonMaxReflections maxReps lg w w').card : ℤ)) ∧
        ∀ w w' : I, w' ∈ maxReps → w ∈ maxReps → w' < w → lg w = lg w' + 2 →
          (openBruhatInterval w' w).card = 2 → (openParabolicBruhatInterval maxReps w' w).Nonempty →
          b w w' = 1 - (2 - ((openParabolicBruhatInterval maxReps w' w).card : ℤ))) := rfl
/-- Characterization of `PaperLib.RepresentationTheory.SatisfiesParabolicBGGResolution`. -/
theorem satisfiesParabolicBGGResolution_iff {maxReps : Finset I} {lg : I → ℕ}
    {b : I → I → ℤ} : SatisfiesParabolicBGGResolution maxReps lg b ↔
      (∀ w w' : I, w' ∈ maxReps → w' < w → lg w = lg w' + 1 →
          b w w' = 1 - ((downwardNonMaxReflections maxReps lg w w').card : ℤ)) ∧
        ∀ w w' : I, w' ∈ maxReps → w ∈ maxReps → w' < w → lg w = lg w' + 2 →
          (openBruhatInterval w' w).card = 2 → (openParabolicBruhatInterval maxReps w' w).Nonempty →
          b w w' = 1 - (2 - ((openParabolicBruhatInterval maxReps w' w).card : ℤ)) := Iff.rfl
/-- `parabolicBGGResolutionMult maxReps lg` satisfies `SatisfiesParabolicBGGResolution`. -/
theorem satisfiesParabolicBGGResolution_parabolicBGGResolutionMult (maxReps : Finset I)
    (lg : I → ℕ) :
    SatisfiesParabolicBGGResolution maxReps lg (parabolicBGGResolutionMult maxReps lg) := by
  refine ⟨fun w w' _ hlt hlen ↦ ?_, fun w w' _ _ hlt hlen hdiam hne ↦ ?_⟩ <;>
  · have hne_ww' : w ≠ w' := (ne_of_lt hlt).symm; simp_all [parabolicBGGResolutionMult]
/-- Any $b = \mathrm{parabolicBGGResolutionMult}$ satisfies `SatisfiesParabolicBGGResolution`. -/
theorem satisfiesParabolicBGGResolution_of_eq (maxReps : Finset I) (lg : I → ℕ) {b : I → I → ℤ}
    (hb : b = parabolicBGGResolutionMult maxReps lg) :
    SatisfiesParabolicBGGResolution maxReps lg b :=
  hb ▸ satisfiesParabolicBGGResolution_parabolicBGGResolutionMult maxReps lg
/-- Parabolic Verma multiplicity at codimension $1$: $b(w, w') = 1$. -/
theorem bggVermaMult_codim_one {maxReps : Finset I} {lg : I → ℕ} {b : I → I → ℤ}
    (hmono : StrictMono lg) (hres : SatisfiesParabolicBGGResolution maxReps lg b)
    {w w' : I} (hw' : w' ∈ maxReps) (hlt : w' < w) (hlen : lg w = lg w' + 1) : b w w' = 1 := by
  rw [hres.1 w w' hw' hlt hlen,
    downwardNonMaxReflections_eq_empty_of_codim_one hmono hw' hlen, Finset.card_empty]; omega
/-- Parabolic Verma multiplicity at codimension $2$ when $|(w', w)_{I_{\max}}| = 2$. -/
theorem bggVermaMult_codim_two_of_card_eq_two {maxReps : Finset I} {lg : I → ℕ} {b : I → I → ℤ}
    (hres : SatisfiesParabolicBGGResolution maxReps lg b) {w w' : I}
    (hw' : w' ∈ maxReps) (hw : w ∈ maxReps) (hlt : w' < w) (hlen : lg w = lg w' + 2)
    (hdiam : (openBruhatInterval w' w).card = 2)
    (hfull : (openParabolicBruhatInterval maxReps w' w).card = 2) : b w w' = 1 := by
  rw [hres.2 w w' hw' hw hlt hlen hdiam (Finset.card_pos.mp (by omega)), hfull]; omega
/-- Parabolic Verma multiplicity at codimension $2$ when $|(w', w)_{I_{\max}}| = 1$. -/
theorem bggVermaMult_codim_two_of_card_eq_one {maxReps : Finset I} {lg : I → ℕ} {b : I → I → ℤ}
    (hres : SatisfiesParabolicBGGResolution maxReps lg b) {w w' : I}
    (hw' : w' ∈ maxReps) (hw : w ∈ maxReps) (hlt : w' < w) (hlen : lg w = lg w' + 2)
    (hdiam : (openBruhatInterval w' w).card = 2)
    (hcard1 : (openParabolicBruhatInterval maxReps w' w).card = 1) : b w w' = 0 := by
  rw [hres.2 w w' hw' hw hlt hlen hdiam (Finset.card_pos.mp (by omega)), hcard1]; omega
end ParabolicBGGResolution

section CompanionCycleInduction
section MultiplicityMatrices
variable {I : Type*} [PartialOrder I] [Fintype I] {b a c c' : I → I → ℤ}
/-- Companion cycle vanishing at codimension $1$: if $[w', w] = \{w', w\}$ with $c(w, w') = 1$
and $b(w, w') = 1$, then $a(w, w') = 0$. -/
theorem charCycleMult_codim_one_eq_zero (h : IsCharacteristicCycleSpecialization b a c c')
    {w w' : I} (hw'w : w' < w) (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = w)
    (hc : c w w' = 1) (hb : b w w' = 1) : a w w' = 0 := by
  classical
  have hconv := h.verma_eq_sum w w'
  rw [conv_eq_sum_of_interval h.bgg_unitriangular h.char_unitriangular w w' {w', w}
    (fun u hw'u huw hnot ↦ by rcases hinterval u hw'u huw with rfl | rfl <;> simp at hnot),
    Finset.sum_pair (ne_of_lt hw'w), hb, h.char_unitriangular.1 w',
    h.bgg_unitriangular.1 w] at hconv; omega
/-- Specialized Verma cycle multiplicity at codimension $2$ for $[w', w] = \{w', u_1, u_2, w\}$. -/
theorem vermaCycleMult_codim_two_full_eq (h : IsCharacteristicCycleSpecialization b a c c')
    {w w' u₁ u₂ : I} (hw'w : w' < w)
    (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = u₁ ∨ u = u₂ ∨ u = w)
    (hb : b w w' = 1) (ha₁ : a u₁ w' = 0) (ha₂ : a u₂ w' = 0) : c w w' = 1 + a w w' := by
  classical
  rw [h.verma_eq_sum w w', conv_eq_sum_of_interval h.bgg_unitriangular h.char_unitriangular w w'
    {w', w} (fun u hw'u huw hnot ↦ by
      rcases hinterval u hw'u huw with rfl | rfl | rfl | rfl <;> simp_all),
    Finset.sum_pair (ne_of_lt hw'w), hb, h.char_unitriangular.1 w', h.bgg_unitriangular.1 w]; omega
/-- Component cycle positivity at codimension $2$ for a full diamond: $0 < c'(w, w')$. -/
theorem componentCycleMult_codim_two_full_pos (h : IsCharacteristicCycleSpecialization b a c c')
    {w w' u₁ u₂ : I} (hw'w : w' < w)
    (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = u₁ ∨ u = u₂ ∨ u = w)
    (hb : b w w' = 1) (ha₁ : a u₁ w' = 0) (ha₂ : a u₂ w' = 0) : 0 < c' w w' := by
  rw [h.component_pos_iff w w', vermaCycleMult_codim_two_full_eq h hw'w hinterval hb ha₁ ha₂]
  have ha_nonneg := h.char_nonnegUnitriangular.nonneg w w'; omega
/-- Specialized Verma cycle multiplicity at codimension $2$ for $[w', w] = \{w', u_1, w\}$. -/
theorem vermaCycleMult_codim_two_not_full_eq (h : IsCharacteristicCycleSpecialization b a c c')
    {w w' u₁ : I} (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = u₁ ∨ u = w)
    (hb : b w w' = 0) (ha₁ : a u₁ w' = 0) : c w w' = a w w' := by
  classical
  rw [h.verma_eq_sum w w', conv_eq_sum_of_interval h.bgg_unitriangular h.char_unitriangular w w' {w}
    (fun u hw'u huw hnot ↦ by rcases hinterval u hw'u huw with rfl | rfl | rfl <;> simp_all),
    Finset.sum_singleton, h.bgg_unitriangular.1 w, one_mul]
/-- Simple characteristic cycle multiplicity at codimension $2$ for non-full $[w', w]$:
$a(w, w') = 1$. -/
theorem charCycleMult_codim_two_not_full_eq_one (h : IsCharacteristicCycleSpecialization b a c c')
    {w w' u₁ : I} (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = u₁ ∨ u = w)
    (hc : c w w' = 1) (hb : b w w' = 0) (ha₁ : a u₁ w' = 0) : a w w' = 1 :=
  (vermaCycleMult_codim_two_not_full_eq h hinterval hb ha₁).symm.trans hc
/-- Simple characteristic cycle positivity at codimension $2$ for non-full $[w', w]$. -/
theorem charCycleMult_codim_two_not_full_pos (h : IsCharacteristicCycleSpecialization b a c c')
    {w w' u₁ : I} (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = u₁ ∨ u = w)
    (hc : c w w' = 1) (hb : b w w' = 0) (ha₁ : a u₁ w' = 0) : 0 < a w w' := by
  rw [charCycleMult_codim_two_not_full_eq_one h hinterval hc hb ha₁]; omega
/-- Simultaneous positivity $0 < a(w, w')$ and $0 < c'(w, w')$ for non-full $[w', w]$. -/
theorem componentCycleMult_codim_two_not_full_pos
    (h : IsCharacteristicCycleSpecialization b a c c') {w w' u₁ : I}
    (hinterval : ∀ u : I, w' ≤ u → u ≤ w → u = w' ∨ u = u₁ ∨ u = w)
    (hc : c w w' = 1) (hb : b w w' = 0) (ha₁ : a u₁ w' = 0) : 0 < a w w' ∧ 0 < c' w w' := by
  have ha_pos := charCycleMult_codim_two_not_full_pos h hinterval hc hb ha₁
  exact ⟨ha_pos, h.component_pos_of_char_pos ha_pos⟩
end MultiplicityMatrices

section CycleVectors
variable {I : Type*}
/-- Companion cycle-vector induction at codimension $1$ in $Z^0(Z_P) = (I \to \mathbb{Z})$. -/
theorem companionCycleVec_codim_one_eq {Nw₀ Nwy : I → ℤ} {w₀ wy : I} (hne : wy ≠ w₀) {m k m' : ℤ}
    (hsum : ∀ u : I, Nw₀ u + Nwy u = m * (steinbergCycleBasis w₀ u + steinbergCycleBasis wy u))
    (hw₀ : ∀ u : I, Nw₀ u = k * steinbergCycleBasis w₀ u)
    (hwy : ∀ u : I, Nwy u = m' * steinbergCycleBasis wy u) : m' = m := by
  have hval := hsum wy
  rw [hw₀ wy, hwy wy, steinbergCycleBasis_of_ne hne.symm, steinbergCycleBasis_self] at hval; omega
/-- Companion cycle-vector induction at codimension $2$ for a full diamond in $I \to \mathbb{Z}$. -/
theorem companionCycleVec_codim_two_full_eq {Nwy Nu₁ Nu₂ Nw : I → ℤ} {wy u₁ u₂ w : I}
    (h1 : u₁ ≠ wy) (h2 : u₂ ≠ wy) (hw : w ≠ wy) {m m' : ℤ}
    (hwy : ∀ u : I, Nwy u = m' * steinbergCycleBasis wy u)
    (hu₁ : ∀ u : I, Nwy u + Nu₁ u = m * (steinbergCycleBasis wy u + steinbergCycleBasis u₁ u))
    (hu₂ : ∀ u : I, Nwy u + Nu₂ u = m * (steinbergCycleBasis wy u + steinbergCycleBasis u₂ u))
    (hdiam : ∀ u : I, Nwy u + Nu₁ u + Nu₂ u + Nw u =
      m * (steinbergCycleBasis wy u + steinbergCycleBasis u₁ u +
        steinbergCycleBasis u₂ u + steinbergCycleBasis w u))
    (hpos₁ : 0 ≤ Nu₁ wy) (hposw : 0 ≤ Nw wy) : m' = m := by
  have hv_wy := hwy wy; have hv₁ := hu₁ wy; have hv₂ := hu₂ wy; have hvd := hdiam wy
  rw [steinbergCycleBasis_self] at hv_wy hv₁ hv₂ hvd
  rw [steinbergCycleBasis_of_ne h1] at hv₁ hvd; rw [steinbergCycleBasis_of_ne h2] at hv₂ hvd
  rw [steinbergCycleBasis_of_ne hw] at hvd; omega
/-- Companion cycle-vector coefficient identity at codimension $2$ for non-full intervals. -/
theorem companionCycleVec_codim_two_not_full_coeff_eq {Nu₁ Nw : I → ℤ} {wy u₁ w : I}
    (h1 : u₁ ≠ wy) (hw : w ≠ wy) {a₀ a₁ awy : ℤ} (hw_rel : ∀ u : I, Nu₁ u + Nw u =
      a₀ * steinbergCycleBasis w u + a₁ * steinbergCycleBasis u₁ u +
        awy * steinbergCycleBasis wy u) : Nu₁ wy + Nw wy = awy := by
  have hvw := hw_rel wy
  rw [steinbergCycleBasis_of_ne hw, steinbergCycleBasis_of_ne h1, steinbergCycleBasis_self] at hvw
  omega
/-- Companion cycle-vector induction at codimension $2$ for non-full $[w_y, w]_{\max}$. -/
theorem companionCycleVec_codim_two_not_full_eq {Nwy Nu₁ Nw : I → ℤ} {wy u₁ w : I}
    (h1 : u₁ ≠ wy) (hw : w ≠ wy) {m m' a₀ a₁ awy : ℤ}
    (hwy : ∀ u : I, Nwy u = m' * steinbergCycleBasis wy u)
    (hu₁ : ∀ u : I, Nwy u + Nu₁ u = m * (steinbergCycleBasis wy u + steinbergCycleBasis u₁ u))
    (hw_rel : ∀ u : I, Nu₁ u + Nw u =
      a₀ * steinbergCycleBasis w u + a₁ * steinbergCycleBasis u₁ u +
        awy * steinbergCycleBasis wy u)
    (hpos₁ : 0 ≤ Nu₁ wy) (hposw : awy ≤ Nw wy) : m' = m := by
  have hv_wy := hwy wy; have hv₁ := hu₁ wy
  have hvw := companionCycleVec_codim_two_not_full_coeff_eq h1 hw hw_rel
  rw [steinbergCycleBasis_self] at hv_wy hv₁; rw [steinbergCycleBasis_of_ne h1] at hv₁; omega
end CycleVectors
end CompanionCycleInduction

section DiamondWitnesses
/-- Standard rank function $\lg(i, j) = i + j$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
@[expose] def diamondLg (p : Fin 2 × Fin 2) : ℕ := p.1.val + p.2.val
/-- Evaluation of `PaperLib.RepresentationTheory.diamondLg` on a pair $(i, j)$. -/
@[simp, grind =] theorem diamondLg_apply (p : Fin 2 × Fin 2) :
    diamondLg p = p.1.val + p.2.val := rfl
/-- `PaperLib.RepresentationTheory.diamondLg` is strictly monotone on the rank-$2$ diamond poset. -/
theorem strictMono_diamondLg : StrictMono diamondLg := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hlt
  rw [lt_iff_le_not_ge, Prod.mk_le_mk, Prod.mk_le_mk] at hlt; dsimp only [diamondLg]; omega
/-- Zeta incidence kernel $\zeta(w, w') = [w' \le w]$ on the rank-$2$ diamond poset. -/
@[expose] def diamondZetaKernel (w w' : Fin 2 × Fin 2) : ℤ := if w' ≤ w then 1 else 0
/-- Pointwise evaluation of `PaperLib.RepresentationTheory.diamondZetaKernel`. -/
@[simp, grind =] theorem diamondZetaKernel_apply (w w' : Fin 2 × Fin 2) :
    diamondZetaKernel w w' = if w' ≤ w then 1 else 0 := rfl
/-- Positive witness: `diamondZetaKernel` is nonnegative poset-unitriangular. -/
theorem isNonnegPosetUnitriangular_diamondZetaKernel :
    IsNonnegPosetUnitriangular diamondZetaKernel := by
  refine ⟨⟨fun w ↦ by simp, fun w w' hnot ↦ by simp [hnot]⟩, fun w w' ↦ ?_⟩
  dsimp only [diamondZetaKernel]; split_ifs <;> omega
/-- Negative witness: the zero kernel on $\mathrm{Fin}\,2^2$ fails `IsPosetUnitriangular`. -/
theorem not_isPosetUnitriangular_zero :
    ¬ IsPosetUnitriangular (fun _ _ : Fin 2 × Fin 2 ↦ (0 : ℤ)) :=
  fun h ↦ by have h0 := h.diag_eq_one (0, 0); omega
/-- Separation witness: a poset-unitriangular kernel on $\mathrm{Fin}\,2^2$ need not be $\ge 0$. -/
theorem exists_isPosetUnitriangular_not_nonneg_diamond :
    ∃ M : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℤ,
      IsPosetUnitriangular M ∧ ¬ IsNonnegPosetUnitriangular M := by
  refine ⟨fun w w' ↦ if w = w' then 1 else if w' ≤ w then -1 else 0,
    ⟨fun w ↦ by simp, fun w w' hnot ↦ by simp [show w ≠ w' from fun h ↦ hnot (h ▸ le_rfl), hnot]⟩,
    fun h ↦ by have hneg := h.nonneg (1, 0) (0, 0); revert hneg; decide⟩
/-- Positive witness for `IsCharacteristicCycleSpecialization` on $\mathrm{Fin}\,2^2$. -/
theorem isCharacteristicCycleSpecialization_diamond :
    IsCharacteristicCycleSpecialization diamondZetaKernel steinbergCycleBasis
      diamondZetaKernel diamondZetaKernel := by
  refine ⟨isNonnegPosetUnitriangular_diamondZetaKernel,
    isNonnegPosetUnitriangular_steinbergCycleBasis, fun w w' ↦ ?_,
    isNonnegPosetUnitriangular_diamondZetaKernel.isPosetUnitriangular,
    fun _ _ ↦ le_rfl, fun _ _ ↦ Iff.rfl⟩
  rw [Finset.sum_eq_single w' (fun u _ hne ↦ by rw [steinbergCycleBasis_of_ne hne, mul_zero])
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ w')))]; simp
/-- Negative witness: the all-zero quadruple fails `IsCharacteristicCycleSpecialization`. -/
theorem not_isCharacteristicCycleSpecialization_zero :
    ¬ IsCharacteristicCycleSpecialization
      (fun _ _ : Fin 2 × Fin 2 ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  fun h ↦ not_isPosetUnitriangular_zero h.bgg_unitriangular
/-- Explicit open Bruhat interval $((0, 0), (1, 1))$ in $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$. -/
theorem openBruhatInterval_diamond_bot_top :
    openBruhatInterval ((0, 0) : Fin 2 × Fin 2) (1, 1) = {(0, 1), (1, 0)} := by
  ext ⟨i, j⟩; rw [mem_openBruhatInterval_iff, Finset.mem_insert, Finset.mem_singleton]
  revert i j; simp only [lt_iff_le_not_ge, Fin.forall_fin_two]; decide
/-- The open Bruhat interval $((0, 0), (1, 1))$ in $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ has
cardinality $2$. -/
theorem card_openBruhatInterval_diamond_bot_top :
    (openBruhatInterval ((0, 0) : Fin 2 × Fin 2) (1, 1)).card = 2 := by
  rw [openBruhatInterval_diamond_bot_top]; decide
/-- The full open parabolic Bruhat interval $((0, 0), (1, 1))$ has cardinality $2$. -/
theorem card_openParabolicBruhatInterval_univ_diamond_bot_top :
    (openParabolicBruhatInterval Finset.univ ((0, 0) : Fin 2 × Fin 2) (1, 1)).card = 2 := by
  have heq : openParabolicBruhatInterval Finset.univ ((0, 0) : Fin 2 × Fin 2) (1, 1) =
      openBruhatInterval (0, 0) (1, 1) := by ext u; simp
  rw [heq, card_openBruhatInterval_diamond_bot_top]
/-- Positive witness: `diamondZetaKernel` satisfies `SatisfiesParabolicBGGResolution`. -/
theorem satisfiesParabolicBGGResolution_diamond :
    SatisfiesParabolicBGGResolution Finset.univ diamondLg diamondZetaKernel := by
  refine ⟨fun w w' hw' hlt hlen ↦ ?_, fun ⟨i, j⟩ ⟨i', j'⟩ _ _ hlt hlen _ _ ↦ ?_⟩
  · rw [downwardNonMaxReflections_eq_empty_of_codim_one strictMono_diamondLg hw' hlen,
      Finset.card_empty]; simp [le_of_lt hlt]
  · have hi := i.isLt; have hj := j.isLt; have hi' := i'.isLt; have hj' := j'.isLt
    dsimp only [diamondLg] at hlen
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 1 ∧ j = 1 ∧ i' = 0 ∧ j' = 0 :=
      ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    rw [card_openParabolicBruhatInterval_univ_diamond_bot_top]; simp [le_of_lt hlt]
/-- Negative witness: the zero matrix fails `SatisfiesParabolicBGGResolution` at codimension $1$. -/
theorem not_satisfiesParabolicBGGResolution_zero :
    ¬ SatisfiesParabolicBGGResolution Finset.univ diamondLg
      (fun _ _ : Fin 2 × Fin 2 ↦ (0 : ℤ)) := by
  intro h
  have hlt : ((0, 0) : Fin 2 × Fin 2) < (1, 0) := by rw [lt_iff_le_not_ge]; decide
  have hc1 := bggVermaMult_codim_one strictMono_diamondLg h (Finset.mem_univ (0, 0)) hlt rfl
  omega
/-- Non-vacuity witness on a nontrivial poset with active codimension-$1$ and -$2$ diamonds. -/
theorem exists_nontrivial_characteristicCycleSpecialization :
    ∃ (I : Type) (_ : Nontrivial I) (_ : PartialOrder I) (_ : Fintype I) (maxReps : Finset I)
      (lg : I → ℕ) (b a c c' : I → I → ℤ), StrictMono lg ∧
      IsCharacteristicCycleSpecialization b a c c' ∧ SatisfiesParabolicBGGResolution maxReps lg b ∧
      ∃ w₀ w₁ w₂ : I, w₀ ∈ maxReps ∧ w₂ ∈ maxReps ∧ w₀ < w₁ ∧ lg w₁ = lg w₀ + 1 ∧ w₀ < w₂ ∧
        lg w₂ = lg w₀ + 2 ∧ (openBruhatInterval w₀ w₂).card = 2 ∧
        (openParabolicBruhatInterval maxReps w₀ w₂).card = 2 := by
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, inferInstance, Finset.univ, diamondLg,
    diamondZetaKernel, steinbergCycleBasis, diamondZetaKernel, diamondZetaKernel,
    strictMono_diamondLg, isCharacteristicCycleSpecialization_diamond,
    satisfiesParabolicBGGResolution_diamond, (0, 0), (1, 0), (1, 1), Finset.mem_univ _,
    Finset.mem_univ _, ?_, rfl, ?_, rfl, card_openBruhatInterval_diamond_bot_top,
    card_openParabolicBruhatInterval_univ_diamond_bot_top⟩ <;> (rw [lt_iff_le_not_ge]; decide)
end DiamondWitnesses
end PaperLib.RepresentationTheory
