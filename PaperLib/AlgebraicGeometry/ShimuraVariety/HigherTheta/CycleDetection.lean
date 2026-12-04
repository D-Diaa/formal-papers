module

public import PaperLib.AlgebraicGeometry.Divisor.Numerical
public import PaperLib.AlgebraicGeometry.ShimuraVariety.HigherTheta.CycleModularity
public import PaperLib.NumberTheory.ShimuraVariety.ExcessVirtualClass
public import TauCeti.AlgebraicGeometry.Chow.Pushforward

/-!
# Multi-Leg Corank Excess Cycles, Chow 0-Cycle Degree, and Numerical Cycle Detection

This module develops the geometric and intersection-theoretic companions to the Borcherds–Zhang
weak-to-strong modularity theorem
(`PaperLib.AlgebraicGeometry.ShimuraVariety.HigherTheta.CycleModularity`):

1. **Multi-leg corank excess virtual cycles**:
   `PaperLib.AlgebraicGeometry.HigherTheta.corankExcessFactor` ($\varepsilon_r(\xi, c) :=
   \prod_{k = 0}^{r - 1} \xi_k^c$) and
   `PaperLib.AlgebraicGeometry.HigherTheta.virtualHigherSpecialCycle`
   ($Z_r^{\mathrm{vir}}(\xi, c, z) := \varepsilon_r(\xi, c) \cdot z$), together with corank-$0$ and
   $0$-leg normalizations, Klingen–Siegel corank additivity, and specialization of Fulton's
   subset-indexed `ExcessIntersection.excessVirtualClass`.
2. **Rationalized Chow $0$-cycle pushforward and degree compatibility**:
   base-changed $0$-cycle pushforward
   `PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesPushforward` and degree
   `PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesDegree` over a field $k$, satisfying
   $\deg_{k, Y, \mathbb{Q}} \circ f_{*, \mathbb{Q}} = \deg_{k, X, \mathbb{Q}}$ and preserving scalar
   modularity of $0$-cycle generating series.
3. **Numerical-quotient and Picard–curve intersection modularity detection**:
   point separation of `PaperLib.AlgebraicGeometry.HigherTheta.ratNumericalEval` on
   $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$, equivalence between strong
   $A$-modularity in $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$ and scalar
   modularity of all pairing series
   (`PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_ratNumerical_iff`),
   and specialization to families of proper regular integral curves on a scheme $X$
   (`PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_curveFamily_iff`).

## Main definitions

* `PaperLib.AlgebraicGeometry.HigherTheta.corankExcessFactor`,
  `PaperLib.AlgebraicGeometry.HigherTheta.virtualHigherSpecialCycle`: $r$-leg corank-$c$ excess
  multipliers and virtual higher special cycles.
* `PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesDegree`,
  `PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesPushforward`: rationalized Chow $0$-cycle
  degree and pushforward homomorphisms over a field $k$.
* `PaperLib.AlgebraicGeometry.HigherTheta.ratNumericalEval`,
  `PaperLib.AlgebraicGeometry.HigherTheta.ratNumericalSeries`: evaluation functionals and
  rationalized numerical quotient generating series attached to an integral bilinear pairing.

## Main results

* `PaperLib.AlgebraicGeometry.HigherTheta.corankExcessFactor_add`,
  `PaperLib.AlgebraicGeometry.HigherTheta.virtualHigherSpecialCycle_add`,
  `PaperLib.AlgebraicGeometry.HigherTheta.excessVirtualClass_corank_factorized`,
  `PaperLib.AlgebraicGeometry.HigherTheta.excessVirtualClass_corank_zero_transverse`:
  Klingen–Siegel corank additivity and Fulton excess specialization.
* `PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesDegree_comp_pushforward`,
  `PaperLib.AlgebraicGeometry.HigherTheta.IsStronglyModular.ratZeroCyclesDegree_mem`,
  `PaperLib.AlgebraicGeometry.HigherTheta.IsStronglyModular.ratZeroCyclesDegree_pushforward_mem`:
  pushforward invariance of rationalized Chow $0$-cycle degree and scalar modularity preservation.
* `PaperLib.AlgebraicGeometry.HigherTheta.isSeparatingDualSet_ratNumericalEval`,
  `PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_ratNumerical_iff`,
  `PaperLib.AlgebraicGeometry.HigherTheta.isStronglyModular_curveFamily_iff`: point separation and
  modularity criteria on rationalized numerical quotients and Picard–curve intersection pairings.

## References

* Jan Hendrik Bruinier, Gerard van der Geer, Günter Harder, and Don Zagier,
  *The 1-2-3 of Modular Forms*, Springer, 2008, doi:10.1007/978-3-540-74119-0.
* Stephen S. Kudla and John J. Millson, *Intersection numbers of cycles on locally symmetric spaces
  and Fourier coefficients of holomorphic modular forms in several complex variables*,
  Publications mathématiques de l'IHÉS (1990), doi:10.1007/bf02699880.
* Richard E. Borcherds, *The Gross-Kohnen-Zagier theorem in higher dimensions*,
  Duke Mathematical Journal (1999), doi:10.1215/s0012-7094-99-09710-7.
-/

public section

namespace PaperLib.AlgebraicGeometry.HigherTheta

open scoped TensorProduct
open CategoryTheory _root_.AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

/-! ### Multi-leg corank excess virtual cycles and Fulton specialization -/

section CorankExcessLaws

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

/-- The $r$-leg corank-$c$ excess multiplier
$\varepsilon_r(\xi, c) := \prod_{k = 0}^{r - 1} \xi_k^c \in R$ attached to legwise Chern classes
$\xi : \mathrm{Fin}\,r \to R$ and corank $c \in \mathbb{N}$. -/
@[expose]
def corankExcessFactor {r : ℕ} (ξ : Fin r → R) (c : ℕ) : R :=
  ∏ k : Fin r, ξ k ^ c

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.corankExcessFactor`. -/
theorem corankExcessFactor_def {r : ℕ} (ξ : Fin r → R) (c : ℕ) :
    corankExcessFactor ξ c = ∏ k : Fin r, ξ k ^ c :=
  rfl

/-- The corank-adjusted virtual higher special cycle
$Z_r^{\mathrm{vir}}(\xi, c, z) := \varepsilon_r(\xi, c) \cdot z \in W$. -/
@[expose]
def virtualHigherSpecialCycle {r : ℕ} (ξ : Fin r → R) (c : ℕ) (z : W) : W :=
  corankExcessFactor ξ c • z

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.HigherTheta.virtualHigherSpecialCycle`. -/
theorem virtualHigherSpecialCycle_def {r : ℕ} (ξ : Fin r → R) (c : ℕ) (z : W) :
    virtualHigherSpecialCycle ξ c z = corankExcessFactor ξ c • z :=
  rfl

/-- At corank `0`, the excess multiplier $\varepsilon_r(\xi, 0)$ equals `1`. -/
@[simp, grind =]
theorem corankExcessFactor_zero_right {r : ℕ} (ξ : Fin r → R) :
    corankExcessFactor ξ 0 = 1 := by
  simp [corankExcessFactor]

/-- At corank `0`, the virtual higher special cycle equals the primitive cycle `z`. -/
@[simp, grind =]
theorem virtualHigherSpecialCycle_zero_right {r : ℕ} (ξ : Fin r → R) (z : W) :
    virtualHigherSpecialCycle ξ 0 z = z := by
  simp [virtualHigherSpecialCycle]

/-- With `0` legs, the excess multiplier $\varepsilon_0(\xi, c)$ equals `1`. -/
@[simp, grind =]
theorem corankExcessFactor_zero_legs (ξ : Fin 0 → R) (c : ℕ) :
    corankExcessFactor ξ c = 1 := by
  simp [corankExcessFactor]

/-- With `0` legs, the virtual higher special cycle equals the primitive cycle `z`. -/
@[simp, grind =]
theorem virtualHigherSpecialCycle_zero_legs (ξ : Fin 0 → R) (c : ℕ) (z : W) :
    virtualHigherSpecialCycle ξ c z = z := by
  simp [virtualHigherSpecialCycle]

/-- **Klingen–Siegel corank additivity** for the $r$-leg excess multiplier:
$\varepsilon_r(\xi, c_1 + c_2) = \varepsilon_r(\xi, c_1) \cdot \varepsilon_r(\xi, c_2)$. -/
theorem corankExcessFactor_add {r : ℕ} (ξ : Fin r → R) (c₁ c₂ : ℕ) :
    corankExcessFactor ξ (c₁ + c₂) = corankExcessFactor ξ c₁ * corankExcessFactor ξ c₂ := by
  simp only [corankExcessFactor, pow_add, Finset.prod_mul_distrib]

/-- **Klingen–Siegel corank additivity** for virtual higher special cycles:
$Z_r^{\mathrm{vir}}(\xi, c_1 + c_2, z) = \varepsilon_r(\xi, c_1) \cdot
Z_r^{\mathrm{vir}}(\xi, c_2, z)$. -/
theorem virtualHigherSpecialCycle_add {r : ℕ} (ξ : Fin r → R) (c₁ c₂ : ℕ) (z : W) :
    virtualHigherSpecialCycle ξ (c₁ + c₂) z =
      corankExcessFactor ξ c₁ • virtualHigherSpecialCycle ξ c₂ z := by
  rw [virtualHigherSpecialCycle_def, virtualHigherSpecialCycle_def, corankExcessFactor_add,
    mul_smul]

/-- **Fulton excess specialization**: with legwise corank-$c$ Chern classes $k \mapsto \xi_k^c$
and factorized transverse base cycles `ExcessIntersection.factorizedBaseCycle ζ`, Fulton's
subset-indexed virtual class equals $\prod_{k = 0}^{r - 1} (\zeta_k + \xi_k^c)$. -/
theorem excessVirtualClass_corank_factorized {r : ℕ} (ξ ζ : Fin r → R) (c : ℕ) :
    ExcessIntersection.excessVirtualClass (fun k ↦ ξ k ^ c)
        (ExcessIntersection.factorizedBaseCycle ζ) =
      ∏ k : Fin r, (ζ k + ξ k ^ c) :=
  ExcessIntersection.excessVirtualClass_factorized (fun k ↦ ξ k ^ c) ζ

/-- When the transverse base classes vanish ($\zeta = 0$), Fulton's excess virtual class with
legwise Chern classes $k \mapsto \xi_k^c$ coincides with `corankExcessFactor ξ c`. -/
theorem excessVirtualClass_corank_zero_transverse {r : ℕ} (ξ : Fin r → R) (c : ℕ) :
    ExcessIntersection.excessVirtualClass (fun k ↦ ξ k ^ c)
        (ExcessIntersection.factorizedBaseCycle (0 : Fin r → R)) =
      corankExcessFactor ξ c := by
  rw [excessVirtualClass_corank_factorized, corankExcessFactor_def]
  simp

end CorankExcessLaws

/-! ### Rationalized Chow 0-cycle degree and pushforward compatibility -/

section RationalZeroCyclesDegreeOnly

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [Scheme.Over X (Spec (.of k))] [CompactSpace X]

/-- Rationalized $0$-cycle degree homomorphism
$\deg_{k, X, \mathbb{Q}} : \mathbb{Q} \otimes_{\mathbb{Z}} Z_0(X) \to_{\mathbb{Q}} \mathbb{Q}$
obtained by scalar extension of `Chow.cyclesDegree` from $\mathbb{Z}$ to $\mathbb{Q}$. -/
@[expose]
noncomputable def ratZeroCyclesDegree :
    (ℚ ⊗[ℤ] Chow.cyclesOfDimension X 0) →ₗ[ℚ] ℚ :=
  ((Algebra.linearMap ℤ ℚ).comp (Chow.cyclesDegree k X).toIntLinearMap).liftBaseChange ℚ

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesDegree`. -/
theorem ratZeroCyclesDegree_def :
    ratZeroCyclesDegree k X =
      ((Algebra.linearMap ℤ ℚ).comp (Chow.cyclesDegree k X).toIntLinearMap).liftBaseChange ℚ :=
  rfl

variable {X}

/-- Evaluation of `ratZeroCyclesDegree k X` on a pure tensor $q \otimes \alpha$. -/
@[simp, grind =]
theorem ratZeroCyclesDegree_tmul (q : ℚ) (α : Chow.cyclesOfDimension X 0) :
    ratZeroCyclesDegree k X (q ⊗ₜ[ℤ] α) = q * (Chow.cyclesDegree k X α : ℚ) := by
  simp [ratZeroCyclesDegree]

variable {k}

/-- Applying `ratZeroCyclesDegree k X` to a strongly $A$-modular rational $0$-cycle series produces
a scalar series in $A$. -/
theorem IsStronglyModular.ratZeroCyclesDegree_mem {ℐ : Type*} {A : Submodule ℚ (ℐ → ℚ)}
    {F : ℐ → ℚ ⊗[ℤ] Chow.cyclesOfDimension X 0} (hF : IsStronglyModular A F) :
    (fun T ↦ ratZeroCyclesDegree k X (F T)) ∈ A :=
  hF.isWeaklyModular {ratZeroCyclesDegree k X} (ratZeroCyclesDegree k X) rfl

end RationalZeroCyclesDegreeOnly

section RationalZeroCyclesPushforward

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- Rationalized $0$-cycle pushforward
$f_{*, \mathbb{Q}} : \mathbb{Q} \otimes_{\mathbb{Z}} Z_0(X) \to_{\mathbb{Q}}
\mathbb{Q} \otimes_{\mathbb{Z}} Z_0(Y)$ obtained by base-changing `Chow.cyclesMap` along
$\mathbb{Z} \to \mathbb{Q}$. -/
@[expose]
noncomputable def ratZeroCyclesPushforward (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [QuasiCompact f] :
    (ℚ ⊗[ℤ] Chow.cyclesOfDimension X 0) →ₗ[ℚ] (ℚ ⊗[ℤ] Chow.cyclesOfDimension Y 0) :=
  LinearMap.baseChange ℚ (Chow.cyclesMap k f (n := 0)).toIntLinearMap

/-- Definitional unfolding of
`PaperLib.AlgebraicGeometry.HigherTheta.ratZeroCyclesPushforward`. -/
theorem ratZeroCyclesPushforward_def (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [QuasiCompact f] :
    ratZeroCyclesPushforward k f =
      LinearMap.baseChange ℚ (Chow.cyclesMap k f (n := 0)).toIntLinearMap :=
  rfl

/-- Evaluation of `ratZeroCyclesPushforward k f` on a pure tensor $q \otimes \alpha$. -/
@[simp, grind =]
theorem ratZeroCyclesPushforward_tmul (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [QuasiCompact f] (q : ℚ) (α : Chow.cyclesOfDimension X 0) :
    ratZeroCyclesPushforward k f (q ⊗ₜ[ℤ] α) = q ⊗ₜ[ℤ] Chow.cyclesMap k f α :=
  rfl

/-- **Pushforward invariance of rationalized $0$-cycle degree**:
$\deg_{k, Y, \mathbb{Q}} \circ f_{*, \mathbb{Q}} = \deg_{k, X, \mathbb{Q}}$. -/
theorem ratZeroCyclesDegree_comp_pushforward [CompactSpace X] [CompactSpace Y]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [QuasiCompact f] :
    (ratZeroCyclesDegree k Y).comp (ratZeroCyclesPushforward k f) = ratZeroCyclesDegree k X := by
  refine TensorProduct.AlgebraTensorModule.ext fun q α ↦ ?_
  simp

/-- Pointwise pushforward invariance of `ratZeroCyclesDegree` on any rationalized $0$-cycle. -/
@[simp]
theorem ratZeroCyclesDegree_pushforward_apply [CompactSpace X] [CompactSpace Y]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [QuasiCompact f]
    (z : ℚ ⊗[ℤ] Chow.cyclesOfDimension X 0) :
    ratZeroCyclesDegree k Y (ratZeroCyclesPushforward k f z) = ratZeroCyclesDegree k X z :=
  LinearMap.congr_fun (ratZeroCyclesDegree_comp_pushforward k f) z

variable {k}

/-- For a strongly $A$-modular rational $0$-cycle series $F$ on $X$ and a quasi-compact morphism
$f : X \to Y$ over $k$, the pushed-forward degree series agrees with the degree series on $X$ and
belongs to $A$. -/
theorem IsStronglyModular.ratZeroCyclesDegree_pushforward_mem [CompactSpace X] [CompactSpace Y]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [QuasiCompact f]
    {ℐ : Type*} {A : Submodule ℚ (ℐ → ℚ)}
    {F : ℐ → ℚ ⊗[ℤ] Chow.cyclesOfDimension X 0} (hF : IsStronglyModular A F) :
    (fun T ↦ ratZeroCyclesDegree k Y (ratZeroCyclesPushforward k f (F T))) =
        (fun T ↦ ratZeroCyclesDegree k X (F T)) ∧
      (fun T ↦ ratZeroCyclesDegree k Y (ratZeroCyclesPushforward k f (F T))) ∈ A := by
  have heq : (fun T ↦ ratZeroCyclesDegree k Y (ratZeroCyclesPushforward k f (F T))) =
      fun T ↦ ratZeroCyclesDegree k X (F T) :=
    funext fun T ↦ ratZeroCyclesDegree_pushforward_apply k f (F T)
  exact ⟨heq, heq.symm ▸ hF.ratZeroCyclesDegree_mem⟩

end RationalZeroCyclesPushforward

/-! ### Numerical quotient and Picard–curve intersection modularity detection -/

section NumericalQuotient

variable {L M ℐ : Type*} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

/-- The $\mathbb{Q}$-linear evaluation functional $\lambda_y \in
\mathrm{Hom}_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b),
\mathbb{Q})$ induced by `TauCeti.ratLeftNumericalPairing` at $y \in M$. -/
@[expose]
noncomputable def ratNumericalEval (y : M) :
    Module.Dual ℚ (ℚ ⊗[ℤ] LeftNumericalQuotient b) where
  toFun z := ratLeftNumericalPairing b z y
  map_add' u v := by rw [map_add, LinearMap.add_apply]
  map_smul' q z := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Evaluation formula for `PaperLib.AlgebraicGeometry.HigherTheta.ratNumericalEval`. -/
@[simp, grind =]
theorem ratNumericalEval_apply (y : M) (z : ℚ ⊗[ℤ] LeftNumericalQuotient b) :
    ratNumericalEval b y z = ratLeftNumericalPairing b z y :=
  rfl

/-- Rationalized numerical quotient series $F_{\mathbb{Q}}(T) := 1 \otimes [F(T)]$ attached to an
integral series $F : \mathcal{I} \to L$ under a $\mathbb{Z}$-bilinear pairing $b$. -/
@[expose]
def ratNumericalSeries (F : ℐ → L) (T : ℐ) : ℚ ⊗[ℤ] LeftNumericalQuotient b :=
  (1 : ℚ) ⊗ₜ[ℤ] leftNumericalQuotientMk b (F T)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.HigherTheta.ratNumericalSeries`. -/
theorem ratNumericalSeries_def (F : ℐ → L) :
    ratNumericalSeries b F = fun T ↦ (1 : ℚ) ⊗ₜ[ℤ] leftNumericalQuotientMk b (F T) :=
  rfl

/-- Pointwise evaluation of `ratNumericalSeries b F` at $T \in \mathcal{I}$. -/
@[simp, grind =]
theorem ratNumericalSeries_apply (F : ℐ → L) (T : ℐ) :
    ratNumericalSeries b F T = (1 : ℚ) ⊗ₜ[ℤ] leftNumericalQuotientMk b (F T) :=
  rfl

/-- The evaluation family $\{\lambda_y \mid y \in M\}$ separates points of the rationalized left
numerical quotient $\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$. -/
theorem isSeparatingDualSet_ratNumericalEval :
    IsSeparatingDualSet (Set.range (ratNumericalEval b)) := by
  intro z hz
  refine ratLeftNumericalPairing_injective b ?_
  rw [map_zero]
  ext y
  exact hz (ratNumericalEval b y) ⟨y, rfl⟩

/-- **Numerical quotient modularity criterion**: for a finite-dimensional $\mathbb{Q}$-subspace
$A \le (\mathcal{I} \to \mathbb{Q})$ and any series $F : \mathcal{I} \to L$, the rationalized
numerical series `ratNumericalSeries b F` is strongly $A$-modular if and only if for every
$y \in M$, the scalar pairing series $T \mapsto (b(F(T), y) : \mathbb{Q})$ belongs to $A$. -/
theorem isStronglyModular_ratNumerical_iff (A : Submodule ℚ (ℐ → ℚ)) [FiniteDimensional ℚ A]
    (F : ℐ → L) :
    IsStronglyModular A (ratNumericalSeries b F) ↔
      ∀ y : M, (fun T ↦ (b (F T) y : ℚ)) ∈ A := by
  rw [isStronglyModular_iff_isWeaklyModular A (isSeparatingDualSet_ratNumericalEval b)]
  constructor
  · intro h y
    have hy := h (ratNumericalEval b y) ⟨y, rfl⟩
    simpa [ratLeftNumericalPairing_tmul_mk] using hy
  · rintro h _ ⟨y, rfl⟩
    simpa [ratLeftNumericalPairing_tmul_mk] using h y

end NumericalQuotient

section CurveFamily

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

variable (k : Type u) [Field k] {X : Scheme.{u}} {κ : Type v} {C : κ → Scheme.{u}}
  [∀ α, Scheme.Over (C α) (Spec (.of k))] [∀ α, IsIntegral (C α)]
  [∀ α (y : CodimensionOnePoint (C α)),
    IsDiscreteValuationRing ((C α).presheaf.stalk (y : C α))]
  [∀ α, IsProper (C α ↘ Spec (.of k))]
  [∀ α, RelativeDimensionLE 1 (C α ↘ Spec (.of k))]
  [∀ α, FiniteDimensional k (Cohomology (InvertibleSheaf.trivial (C α)).obj 1)]
  (ι : ∀ α, C α ⟶ X)

/-- **Picard–curve intersection modularity criterion**: for a family of proper regular integral
curves $(\iota_\alpha : C_\alpha \to X)_{\alpha \in \kappa}$ over $k$, a finite-dimensional
$\mathbb{Q}$-subspace $A \le (\mathcal{I} \to \mathbb{Q})$, and a Picard-valued series
$F : \mathcal{I} \to \mathrm{Additive}(\mathrm{LineBundleClass}\,X)$, the rationalized numerical
quotient series `ratNumericalSeries (LineBundleClass.curveFamilyPairing k ι) F` is strongly
$A$-modular if and only if every curve-intersection series
$T \mapsto ((F(T) \cdot C_\alpha) : \mathbb{Q})$ belongs to $A$. -/
theorem isStronglyModular_curveFamily_iff {ℐ : Type*} (A : Submodule ℚ (ℐ → ℚ))
    [FiniteDimensional ℚ A] (F : ℐ → Additive (LineBundleClass X)) :
    IsStronglyModular A (ratNumericalSeries (LineBundleClass.curveFamilyPairing k ι) F) ↔
      ∀ α : κ,
        (fun T ↦ (LineBundleClass.intersectionNumber k (ι α) (F T).toMul : ℚ)) ∈ A := by
  rw [isStronglyModular_ratNumerical_iff]
  constructor
  · intro h α
    simpa using h (Finsupp.single α 1)
  · intro h y
    have hy : (fun T ↦ (LineBundleClass.curveFamilyPairing k ι (F T) y : ℚ)) =
        y.sum fun α n ↦ (n : ℚ) •
          fun T ↦ (LineBundleClass.intersectionNumber k (ι α) (F T).toMul : ℚ) := by
      ext T
      rw [LineBundleClass.curveFamilyPairing_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp
    rw [hy, Finsupp.sum]
    exact A.sum_mem fun α _ ↦ A.smul_mem (y α : ℚ) (h α)

end CurveFamily

/-! ### Domain-authentic positive and negative witnesses -/

section ConcreteWitnesses

/-- Positive `2`-leg corank-`2` excess multiplier witness over `ℤ`:
`corankExcessFactor ![2, 3] 2 = 36 ≠ 0`. -/
private theorem corankExcessFactor_witness_pos :
    corankExcessFactor (![2, 3] : Fin 2 → ℤ) 2 = 36 ∧
      corankExcessFactor (![2, 3] : Fin 2 → ℤ) 2 ≠ 0 := by
  have hval : corankExcessFactor (![2, 3] : Fin 2 → ℤ) 2 = 36 := by
    rw [corankExcessFactor_def, Fin.prod_univ_two]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Negative `2`-leg corank-`2` excess multiplier witness over `ℤ`: a vanishing leg forces
`corankExcessFactor ![2, 0] 2 = 0`. -/
private theorem corankExcessFactor_witness_vanishing :
    corankExcessFactor (![2, 0] : Fin 2 → ℤ) 2 = 0 := by
  rw [corankExcessFactor_def, Fin.prod_univ_two]
  norm_num

/-- Even with a vanishing leg, the corank-`0` excess multiplier normalizes to `1`. -/
private theorem corankExcessFactor_witness_vanishing_zero :
    corankExcessFactor (![2, 0] : Fin 2 → ℤ) 0 = 1 :=
  corankExcessFactor_zero_right (![2, 0] : Fin 2 → ℤ)

/-- Positive virtual higher special cycle witness on `ℤ`:
`virtualHigherSpecialCycle ![2, 3] 2 5 = 180 ≠ 0`. -/
private theorem virtualHigherSpecialCycle_witness_pos :
    virtualHigherSpecialCycle (![2, 3] : Fin 2 → ℤ) 2 (5 : ℤ) = 180 ∧
      virtualHigherSpecialCycle (![2, 3] : Fin 2 → ℤ) 2 (5 : ℤ) ≠ 0 := by
  have hval : virtualHigherSpecialCycle (![2, 3] : Fin 2 → ℤ) 2 (5 : ℤ) = 180 := by
    rw [virtualHigherSpecialCycle_def, corankExcessFactor_witness_pos.1]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Negative virtual higher special cycle witness on `ℤ`: a vanishing leg kills the corank-`2`
virtual class `virtualHigherSpecialCycle ![2, 0] 2 5 = 0`. -/
private theorem virtualHigherSpecialCycle_witness_vanishing :
    virtualHigherSpecialCycle (![2, 0] : Fin 2 → ℤ) 2 (5 : ℤ) = 0 := by
  rw [virtualHigherSpecialCycle_def, corankExcessFactor_witness_vanishing, zero_smul]

/-- Positive numerical-quotient modularity witness on `LinearMap.mul ℤ ℤ`: the constant sequence
`n ↦ 1` pushes forward to a strongly `constRatSubmodule`-modular numerical series. -/
private theorem isStronglyModular_ratNumerical_const_witness :
    IsStronglyModular constRatSubmodule
      (ratNumericalSeries (LinearMap.mul ℤ ℤ) (fun _ : ℕ ↦ (1 : ℤ))) := by
  rw [isStronglyModular_ratNumerical_iff (LinearMap.mul ℤ ℤ) constRatSubmodule]
  intro y
  rw [mem_constRatSubmodule_iff]
  refine ⟨(y : ℚ), funext fun _ ↦ ?_⟩
  simp

/-- Negative numerical-quotient modularity witness on `LinearMap.mul ℤ ℤ`: the linear sequence
`n ↦ n` does **not** push forward to a strongly `constRatSubmodule`-modular numerical series. -/
private theorem not_isStronglyModular_ratNumerical_linear_witness :
    ¬ IsStronglyModular constRatSubmodule
        (ratNumericalSeries (LinearMap.mul ℤ ℤ) (fun n : ℕ ↦ (n : ℤ))) := by
  rw [isStronglyModular_ratNumerical_iff (LinearMap.mul ℤ ℤ) constRatSubmodule]
  intro h
  have h1 := (mem_constRatSubmodule_iff).mp (h (1 : ℤ))
  rcases h1 with ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1' := congr_fun hc 1
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, LinearMap.mul_apply',
    Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one] at h0 h1'
  exact zero_ne_one (h0.symm.trans h1')

/-- Combined `[Nontrivial]` positive and negative witness for `isStronglyModular_ratNumerical_iff`
over the nontrivial `ℤ`-bilinear pairing `LinearMap.mul ℤ ℤ`. -/
private theorem exists_ratNumerical_modularity_witnesses :
    (∃ F : ℕ → ℤ, IsStronglyModular constRatSubmodule
        (ratNumericalSeries (LinearMap.mul ℤ ℤ) F)) ∧
      ∃ G : ℕ → ℤ, ¬ IsStronglyModular constRatSubmodule
        (ratNumericalSeries (LinearMap.mul ℤ ℤ) G) :=
  ⟨⟨fun _ ↦ 1, isStronglyModular_ratNumerical_const_witness⟩,
    ⟨fun n ↦ (n : ℤ), not_isStronglyModular_ratNumerical_linear_witness⟩⟩

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry.HigherTheta
