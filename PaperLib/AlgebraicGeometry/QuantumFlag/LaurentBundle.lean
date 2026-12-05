module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Abel

/-!
# Two-Chart Algebraic Laurent Bundles and Diagonal Splitting Cohomology

For a commutative ring `R` and an `R`-module `V`, we model algebraic vector bundles on
$\mathbb{P}^1_R = \mathrm{Spec}\,R[z] \cup \mathrm{Spec}\,R[z^{-1}]$ trivialized on the two
standard affine charts and glued along $\mathbb{G}_m = \mathrm{Spec}\,R[z, z^{-1}]$ via Laurent
modules `LaurentModule V = (ℤ →₀ V)` and two-chart Čech complexes (`cechDiff`, `laurentH0`,
`laurentH1`, `posTransition`), proving positive-power kernel/cokernel reductions, monomial shift
bases, and diagonal weight bundle $H^1$ bases on $V_1 = A \to_0 R$.

## Main declarations

* `AlgebraicGeometry.LaurentBundle.LaurentModule`, `posChartSubmodule`, `negChartSubmodule`,
  `strictPosSubmodule`, `projStrictPos`, `projNegChart`, `cechDiff`, `laurentH0`, `laurentH1`,
  `posTransition`, `laurentH0EquivKerPos`, `cokerPosEquivLaurentH1`
* `AlgebraicGeometry.LaurentBundle.monomialShift`, `laurentH0MonomialShiftBasis`,
  `laurentH1MonomialShiftBasis`, `diagonalTransition`, `LaurentObstructionIdx`, `projDiagObs`,
  `liftDiagObs`, `laurentH1DiagonalEquiv`, `laurentH1DiagonalBasis`,
  `finrank_laurentH1_diagonalTransition`
-/

@[expose] public section

namespace AlgebraicGeometry.LaurentBundle

/-! ### 1. Two-Chart Laurent Bundle Čech Complex and Positive-Power Reduction -/

/-- Algebraic Laurent polynomial module $V[z, z^{-1}] = \bigoplus_{m \in \mathbb{Z}} V z^m$. -/
abbrev LaurentModule (V : Type*) [Zero V] : Type _ := ℤ →₀ V

section Submodules

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- Non-negative chart Laurent polynomial submodule $V[z] = \bigoplus_{m \ge 0} V z^m$. -/
noncomputable def posChartSubmodule : Submodule R (ℤ →₀ V) :=
  Finsupp.supported V R {m : ℤ | 0 ≤ m}

lemma posChartSubmodule_def : posChartSubmodule R V = Finsupp.supported V R {m : ℤ | 0 ≤ m} := rfl

@[simp, grind =] lemma mem_posChartSubmodule {f : ℤ →₀ V} :
    f ∈ posChartSubmodule R V ↔ ∀ m ∈ f.support, 0 ≤ m := Iff.rfl

lemma mem_posChartSubmodule_iff {f : ℤ →₀ V} :
    f ∈ posChartSubmodule R V ↔ ∀ m : ℤ, m < 0 → f m = 0 := by
  simp only [posChartSubmodule_def, Finsupp.mem_supported', Set.mem_ofPred, not_le]

lemma single_mem_posChartSubmodule {m : ℤ} (hm : 0 ≤ m) (v : V) :
    Finsupp.single m v ∈ posChartSubmodule R V := Finsupp.single_mem_supported R v hm

/-- Non-positive chart Laurent polynomial submodule $V[z^{-1}] = \bigoplus_{m \le 0} V z^m$. -/
noncomputable def negChartSubmodule : Submodule R (ℤ →₀ V) :=
  Finsupp.supported V R {m : ℤ | m ≤ 0}

lemma negChartSubmodule_def : negChartSubmodule R V = Finsupp.supported V R {m : ℤ | m ≤ 0} := rfl

@[simp, grind =] lemma mem_negChartSubmodule {f : ℤ →₀ V} :
    f ∈ negChartSubmodule R V ↔ ∀ m ∈ f.support, m ≤ 0 := Iff.rfl

lemma mem_negChartSubmodule_iff {f : ℤ →₀ V} :
    f ∈ negChartSubmodule R V ↔ ∀ m : ℤ, 0 < m → f m = 0 := by
  simp only [negChartSubmodule_def, Finsupp.mem_supported', Set.mem_ofPred, not_le]

lemma single_mem_negChartSubmodule {m : ℤ} (hm : m ≤ 0) (v : V) :
    Finsupp.single m v ∈ negChartSubmodule R V := Finsupp.single_mem_supported R v hm

/-- Strictly positive Laurent polynomial submodule $z V[z] = \bigoplus_{m > 0} V z^m$. -/
noncomputable def strictPosSubmodule : Submodule R (ℤ →₀ V) :=
  Finsupp.supported V R {m : ℤ | 0 < m}

lemma strictPosSubmodule_def :
    strictPosSubmodule R V = Finsupp.supported V R {m : ℤ | 0 < m} := rfl

@[simp, grind =] lemma mem_strictPosSubmodule {f : ℤ →₀ V} :
    f ∈ strictPosSubmodule R V ↔ ∀ m ∈ f.support, 0 < m := Iff.rfl

lemma mem_strictPosSubmodule_iff {f : ℤ →₀ V} :
    f ∈ strictPosSubmodule R V ↔ ∀ m : ℤ, m ≤ 0 → f m = 0 := by
  simp only [strictPosSubmodule_def, Finsupp.mem_supported', Set.mem_ofPred, not_lt]

lemma single_mem_strictPosSubmodule {m : ℤ} (hm : 0 < m) (v : V) :
    Finsupp.single m v ∈ strictPosSubmodule R V := Finsupp.single_mem_supported R v hm

/-- Strictly positive Laurent polynomials form an `R`-submodule of $V[z]$. -/
lemma strictPosSubmodule_le_posChartSubmodule :
    strictPosSubmodule R V ≤ posChartSubmodule R V :=
  Finsupp.supported_mono fun _ hm ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hm))

/-- Canonical `R`-linear projection $\pi_{> 0} \colon V[z, z^{-1}] \to z V[z]$. -/
noncomputable def projStrictPos : (ℤ →₀ V) →ₗ[R] strictPosSubmodule R V :=
  Finsupp.restrictDom V R {m : ℤ | 0 < m}

lemma projStrictPos_def : projStrictPos R V = Finsupp.restrictDom V R {m : ℤ | 0 < m} := rfl

@[simp, grind =]
lemma coe_projStrictPos_apply (f : ℤ →₀ V) (m : ℤ) :
    (projStrictPos R V f : ℤ →₀ V) m = if 0 < m then f m else 0 :=
  Finsupp.filter_apply (· ∈ {k : ℤ | 0 < k}) f m

@[simp] lemma projStrictPos_coe (g : strictPosSubmodule R V) :
    projStrictPos R V (g : ℤ →₀ V) = g :=
  LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {m : ℤ | 0 < m}) g

@[simp] lemma projStrictPos_coe_negChart (g : negChartSubmodule R V) :
    projStrictPos R V (g : ℤ →₀ V) = 0 := by
  ext m; rw [coe_projStrictPos_apply, Submodule.coe_zero, Finsupp.zero_apply, ite_eq_right_iff]
  exact (mem_negChartSubmodule_iff R V).mp g.2 m

/-- Canonical `R`-linear projection $\pi_{\le 0} \colon V[z, z^{-1}] \to V[z^{-1}]$. -/
noncomputable def projNegChart : (ℤ →₀ V) →ₗ[R] negChartSubmodule R V :=
  Finsupp.restrictDom V R {m : ℤ | m ≤ 0}

lemma projNegChart_def : projNegChart R V = Finsupp.restrictDom V R {m : ℤ | m ≤ 0} := rfl

@[simp, grind =] lemma coe_projNegChart_apply (f : ℤ →₀ V) (m : ℤ) :
    (projNegChart R V f : ℤ →₀ V) m = if m ≤ 0 then f m else 0 :=
  Finsupp.filter_apply (· ∈ {k : ℤ | k ≤ 0}) f m

@[simp] lemma projNegChart_coe (g : negChartSubmodule R V) :
    projNegChart R V (g : ℤ →₀ V) = g :=
  LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {m : ℤ | m ≤ 0}) g

@[simp] lemma projNegChart_coe_strictPos (g : strictPosSubmodule R V) :
    projNegChart R V (g : ℤ →₀ V) = 0 := by
  ext m; rw [coe_projNegChart_apply, Submodule.coe_zero, Finsupp.zero_apply, ite_eq_right_iff]
  exact (mem_strictPosSubmodule_iff R V).mp g.2 m

/-- Decomposition $f = \pi_{\le 0}(f) + \pi_{> 0}(f)$ in `ℤ →₀ V`. -/
lemma coe_projNegChart_add_coe_projStrictPos (f : ℤ →₀ V) :
    (projNegChart R V f : ℤ →₀ V) + (projStrictPos R V f : ℤ →₀ V) = f := by
  ext m; rw [Finsupp.add_apply, coe_projNegChart_apply, coe_projStrictPos_apply]
  by_cases hm : m ≤ 0 <;> [simp [hm, not_lt.mpr hm]; simp [hm, lt_of_not_ge hm]]

/-- The submodules $V[z^{-1}]$ and $z V[z]$ are complementary in $V[z, z^{-1}]$. -/
theorem isCompl_negChartSubmodule_strictPosSubmodule :
    IsCompl (negChartSubmodule R V) (strictPosSubmodule R V) := by
  refine ⟨Finsupp.disjoint_supported_supported (Set.disjoint_left.mpr fun m (h1 : m ≤ 0)
    (h2 : 0 < m) ↦ not_lt_of_ge h1 h2), codisjoint_iff.mpr ?_⟩
  rw [negChartSubmodule_def, strictPosSubmodule_def, ← Finsupp.supported_union]
  have hunion : ({m : ℤ | m ≤ 0} ∪ {m : ℤ | 0 < m}) = Set.univ := by ext m; simp [le_or_gt]
  rw [hunion, Finsupp.supported_univ]

end Submodules

section CechCohomology

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Two-chart Čech differential $\partial_\Phi(s_0, s_\infty) = s_\infty - \Phi(s_0)$. -/
noncomputable def cechDiff (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    (posChartSubmodule R V × negChartSubmodule R V) →ₗ[R] (ℤ →₀ V) :=
  (negChartSubmodule R V).subtype.comp (LinearMap.snd R _ _) - Φ.comp (LinearMap.fst R _ _)

lemma cechDiff_def (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    cechDiff Φ = (negChartSubmodule R V).subtype.comp (LinearMap.snd R _ _) -
      Φ.comp (LinearMap.fst R _ _) := rfl

@[simp, grind =]
lemma cechDiff_apply (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V))
    (s : posChartSubmodule R V × negChartSubmodule R V) : cechDiff Φ s = (s.2 : ℤ →₀ V) - Φ s.1 :=
  rfl

/-- Global section submodule $H^0(\mathbb{P}^1; \mathcal{E}(\Phi)) = \ker(\partial_\Phi)$. -/
noncomputable def laurentH0 (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    Submodule R (posChartSubmodule R V × negChartSubmodule R V) := LinearMap.ker (cechDiff Φ)

lemma laurentH0_def (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    laurentH0 Φ = LinearMap.ker (cechDiff Φ) := rfl

@[simp, grind =]
lemma mem_laurentH0 (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V))
    {s : posChartSubmodule R V × negChartSubmodule R V} :
    s ∈ laurentH0 Φ ↔ (s.2 : ℤ →₀ V) = Φ s.1 := by
  rw [laurentH0_def, LinearMap.mem_ker, cechDiff_apply, sub_eq_zero]

/-- First Čech cohomology module
$H^1(\mathbb{P}^1; \mathcal{E}(\Phi)) = \mathrm{coker}(\partial_\Phi)$. -/
abbrev laurentH1 (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) : Type _ :=
  (ℤ →₀ V) ⧸ LinearMap.range (cechDiff Φ)

lemma laurentH1_def (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    laurentH1 Φ = ((ℤ →₀ V) ⧸ LinearMap.range (cechDiff Φ)) := rfl

/-- Positive-power truncated transition map $\Phi_{> 0} = \pi_{> 0} \circ \Phi$. -/
noncomputable def posTransition (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    posChartSubmodule R V →ₗ[R] strictPosSubmodule R V := (projStrictPos R V).comp Φ

lemma posTransition_def (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    posTransition Φ = (projStrictPos R V).comp Φ := rfl

@[simp, grind =]
lemma posTransition_apply (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) (u : posChartSubmodule R V) :
    posTransition Φ u = projStrictPos R V (Φ u) := rfl

/-- Projection $(s_0, s_\infty) \mapsto s_0$ identifies $H^0(\mathbb{P}^1; \mathcal{E}(\Phi))$
with $\ker(\Phi_{> 0})$. -/
noncomputable def laurentH0EquivKerPos (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    laurentH0 Φ ≃ₗ[R] LinearMap.ker (posTransition Φ) where
  toFun s := ⟨s.1.1, by
    rw [LinearMap.mem_ker, posTransition_apply, ← (mem_laurentH0 Φ).mp s.2,
      projStrictPos_coe_negChart]⟩
  invFun u := ⟨(u.1, projNegChart R V (Φ u.1)), by
    rw [mem_laurentH0]
    have hu : (projStrictPos R V (Φ u.1) : ℤ →₀ V) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp u.2)
    have hsum := coe_projNegChart_add_coe_projStrictPos R V (Φ u.1)
    rwa [hu, add_zero] at hsum⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv s := by
    ext : 1; refine Prod.ext rfl ?_; dsimp only; rw [← (mem_laurentH0 Φ).mp s.2, projNegChart_coe]
  right_inv _ := rfl

@[simp]
lemma coe_laurentH0EquivKerPos_apply (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V))
    (s : laurentH0 Φ) : (laurentH0EquivKerPos Φ s : posChartSubmodule R V) = s.1.1 := rfl

@[simp]
lemma coe_laurentH0EquivKerPos_symm_apply (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V))
    (u : LinearMap.ker (posTransition Φ)) :
    ((laurentH0EquivKerPos Φ).symm u : posChartSubmodule R V × negChartSubmodule R V) =
      (u.1, projNegChart R V (Φ u.1)) := rfl

/-- Inclusion $z V[z] \hookrightarrow V[z, z^{-1}]$ and projection $\pi_{> 0}$ induce an
`R`-linear isomorphism $\mathrm{coker}(\Phi_{> 0}) \xrightarrow{\sim}
H^1(\mathbb{P}^1; \mathcal{E}(\Phi))$. -/
noncomputable def cokerPosEquivLaurentH1 (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    (strictPosSubmodule R V ⧸ LinearMap.range (posTransition Φ)) ≃ₗ[R] laurentH1 Φ :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (LinearMap.range (posTransition Φ))
      ((Submodule.mkQ (LinearMap.range (cechDiff Φ))).comp (strictPosSubmodule R V).subtype)
      (by
        rintro _ ⟨s₀, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        refine ⟨(-s₀, -projNegChart R V (Φ s₀)), ?_⟩
        rw [cechDiff_apply, Submodule.coe_neg, map_neg, sub_neg_eq_add]
        nth_rw 2 [← coe_projNegChart_add_coe_projStrictPos R V (Φ s₀)]
        exact neg_add_cancel_left _ _))
    (Submodule.liftQ (LinearMap.range (cechDiff Φ))
      ((Submodule.mkQ (LinearMap.range (posTransition Φ))).comp (projStrictPos R V))
      (by
        rintro _ ⟨⟨s₀, sNeg⟩, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, cechDiff_apply, map_sub,
          projStrictPos_coe_negChart, zero_sub, map_neg, neg_eq_zero, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨s₀, rfl⟩))
    (LinearMap.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
        Submodule.mkQ_apply, Submodule.subtype_apply, Submodule.Quotient.eq]
      refine ⟨(0, -projNegChart R V f), ?_⟩
      rw [cechDiff_apply, map_zero, sub_zero, Submodule.coe_neg]
      calc
        -(projNegChart R V f : ℤ →₀ V)
          = (projStrictPos R V f : ℤ →₀ V) -
              ((projNegChart R V f : ℤ →₀ V) + (projStrictPos R V f : ℤ →₀ V)) := by abel
        _ = (projStrictPos R V f : ℤ →₀ V) - f := by rw [coe_projNegChart_add_coe_projStrictPos])
    (LinearMap.ext fun q ↦ by
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp)

@[simp]
lemma cokerPosEquivLaurentH1_mk (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V))
    (g : strictPosSubmodule R V) :
    cokerPosEquivLaurentH1 Φ (Submodule.Quotient.mk g) = Submodule.Quotient.mk (g : ℤ →₀ V) := rfl

@[simp]
lemma cokerPosEquivLaurentH1_symm_mk (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) (f : ℤ →₀ V) :
    (cokerPosEquivLaurentH1 Φ).symm (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (projStrictPos R V f) := rfl

/-- Vanishing of $H^1(\mathbb{P}^1; \mathcal{E}(\Phi))$ iff $\Phi_{> 0}$ is surjective. -/
theorem subsingleton_laurentH1_iff_surjective_posTransition
    (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    Subsingleton (laurentH1 Φ) ↔ Function.Surjective (posTransition Φ) := by
  rw [← (cokerPosEquivLaurentH1 Φ).toEquiv.subsingleton_congr]
  refine ⟨fun _ g ↦ (Submodule.Quotient.mk_eq_zero (LinearMap.range (posTransition Φ))).mp
    (Subsingleton.elim (Submodule.Quotient.mk g) 0), fun hsurj ↦ ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨gy, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.Quotient.eq]; exact hsurj (gx - gy)

/-- Vanishing of $H^0(\mathbb{P}^1; \mathcal{E}(\Phi))$ iff $\Phi_{> 0}$ is injective. -/
theorem subsingleton_laurentH0_iff_injective_posTransition
    (Φ : posChartSubmodule R V →ₗ[R] (ℤ →₀ V)) :
    Subsingleton (laurentH0 Φ) ↔ Function.Injective (posTransition Φ) := by
  rw [(laurentH0EquivKerPos Φ).toEquiv.subsingleton_congr, ← LinearMap.ker_eq_bot]
  refine ⟨fun _ ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ h ▸ inferInstance⟩
  exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (posTransition Φ)) 0)

end CechCohomology

/-! ### 2. Monomial Shifts and Scalar Line Bundles -/

section MonomialShift

/-- Integer translation equivalence `n ↦ n + d` with inverse `m ↦ m - d`. -/
def intAddRightEquiv (d : ℤ) : ℤ ≃ ℤ where
  toFun n := n + d
  invFun m := m - d
  left_inv n := add_sub_cancel_right n d
  right_inv m := sub_add_cancel m d

@[simp, grind =]
lemma intAddRightEquiv_apply (d n : ℤ) : intAddRightEquiv d n = n + d := rfl

@[simp, grind =]
lemma intAddRightEquiv_symm_apply (d m : ℤ) : (intAddRightEquiv d).symm m = m - d := rfl

/-- Scalar monomial shift transition map $\Phi_d(f) = z^d f$, modeling $\mathcal{O}(-d)$. -/
noncomputable def monomialShift (R : Type*) [CommRing R] (d : ℤ) :
    posChartSubmodule R R →ₗ[R] (ℤ →₀ R) :=
  (Finsupp.domLCongr (intAddRightEquiv d)).toLinearMap.comp (posChartSubmodule R R).subtype

lemma monomialShift_def (R : Type*) [CommRing R] (d : ℤ) :
    monomialShift R d = (Finsupp.domLCongr (intAddRightEquiv d)).toLinearMap.comp
      (posChartSubmodule R R).subtype := rfl

@[simp, grind =]
lemma monomialShift_apply (R : Type*) [CommRing R] (d : ℤ) (u : posChartSubmodule R R) (m : ℤ) :
    monomialShift R d u m = (u : ℤ →₀ R) (m - d) := rfl

/-- For $d \le 1$, $H^1(\mathbb{P}^1; \mathcal{E}(\Phi_d))$ vanishes. -/
theorem subsingleton_laurentH1_monomialShift (R : Type*) [CommRing R] {d : ℤ} (hd : d ≤ 1) :
    Subsingleton (laurentH1 (monomialShift R d)) := by
  rw [subsingleton_laurentH1_iff_surjective_posTransition]; intro g
  have hu : Finsupp.domCongr (intAddRightEquiv (-d)) (g : ℤ →₀ R) ∈ posChartSubmodule R R :=
    (mem_posChartSubmodule_iff R R).mpr fun n hn ↦
      (mem_strictPosSubmodule_iff R R).mp g.2 (n - -d) (by omega)
  refine ⟨⟨Finsupp.domCongr (intAddRightEquiv (-d)) (g : ℤ →₀ R), hu⟩, Subtype.ext ?_⟩
  ext m; rw [posTransition_apply, coe_projStrictPos_apply, monomialShift_apply]
  change (if 0 < m then (g : ℤ →₀ R) (m - d - -d) else 0) = (g : ℤ →₀ R) m
  have hmd : m - d - -d = m := by omega
  rw [hmd]; by_cases hm : 0 < m <;>
    [simp [hm]; simp [hm, (mem_strictPosSubmodule_iff R R).mp g.2 m (not_lt.mp hm)]]

/-- For $d \le 0$, $H^0(\mathbb{P}^1; \mathcal{E}(\Phi_d)) \simeq_R (\mathrm{Fin}(1 - d) \to_0 R)$
via the monomial coefficients $\{1, z, \dots, z^{-d}\}$. -/
noncomputable def laurentH0MonomialShiftEquiv (R : Type*) [CommRing R] {d : ℤ} (hd : d ≤ 0) :
    laurentH0 (monomialShift R d) ≃ₗ[R] (Fin (1 - d).toNat →₀ R) :=
  ((laurentH0EquivKerPos (monomialShift R d)).trans
    { toFun u i := (u.1 : ℤ →₀ R) (i.1 : ℤ)
      invFun w :=
        ⟨⟨Finsupp.onFinset (Finset.Ico 0 (1 - d))
            (fun n ↦ if hn : 0 ≤ n ∧ n < 1 - d then w ⟨n.toNat, by omega⟩ else 0)
            fun n hn ↦ Finset.mem_Ico.mpr (by
              by_contra hnot; exact hn (dite_eq_right_iff.mpr fun h ↦ (hnot h).elim)),
          (mem_posChartSubmodule_iff R R).mpr fun n hn ↦
            dite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hn h.1).elim⟩, by
          rw [LinearMap.mem_ker]; refine Subtype.ext (Finsupp.ext fun m ↦ ?_)
          rw [posTransition_apply, coe_projStrictPos_apply, Submodule.coe_zero,
            Finsupp.zero_apply, ite_eq_right_iff]
          intro hm; rw [monomialShift_apply, Finsupp.onFinset_apply]
          exact dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv u := by
        refine Subtype.ext (Subtype.ext (Finsupp.ext fun m ↦ ?_)); rw [Finsupp.onFinset_apply]
        by_cases hmem : 0 ≤ m ∧ m < 1 - d
        · have hm : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hmem.1
          simp [hmem, hm]
        · rw [dite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
          by_cases hneg : m < 0
          · exact ((mem_posChartSubmodule_iff R R).mp u.1.2 m hneg).symm
          · have hpos : 0 < m + d := by omega
            have hker := congrArg (fun x : strictPosSubmodule R R ↦ (x : ℤ →₀ R) (m + d)) u.2
            simpa only [posTransition_apply, coe_projStrictPos_apply, hpos, ↓reduceIte,
              monomialShift_apply, add_sub_cancel_right, Submodule.coe_zero,
              Finsupp.zero_apply] using hker.symm
      right_inv w := by
        ext ⟨j, hj⟩; have hmem : 0 ≤ (j : ℤ) ∧ (j : ℤ) < 1 - d := ⟨Nat.cast_nonneg j, by omega⟩
        simp [hmem] }).trans (Finsupp.linearEquivFunOnFinite R R (Fin (1 - d).toNat)).symm

@[simp]
lemma laurentH0MonomialShiftEquiv_apply (R : Type*) [CommRing R] {d : ℤ} (hd : d ≤ 0)
    (s : laurentH0 (monomialShift R d)) (i : Fin (1 - d).toNat) :
    laurentH0MonomialShiftEquiv R hd s i = (s.1.1 : ℤ →₀ R) (i.1 : ℤ) := rfl

/-- Explicit free `R`-basis $\{1, z, \dots, z^{-d}\}$ of $H^0(\mathbb{P}^1; \mathcal{E}(\Phi_d))$
when $d \le 0$. -/
noncomputable def laurentH0MonomialShiftBasis (R : Type*) [CommRing R] {d : ℤ} (hd : d ≤ 0) :
    Module.Basis (Fin (1 - d).toNat) R (laurentH0 (monomialShift R d)) :=
  Module.Basis.ofRepr (laurentH0MonomialShiftEquiv R hd)

/-- For $d \le 0$ over nontrivial `R`, $\mathrm{finrank}_R H^0(\mathcal{E}(\Phi_d)) = 1 - d$. -/
theorem finrank_laurentH0_monomialShift (R : Type*) [CommRing R] [Nontrivial R] {d : ℤ}
    (hd : d ≤ 0) : Module.finrank R (laurentH0 (monomialShift R d)) = (1 - d).toNat := by
  rw [Module.finrank_eq_card_basis (laurentH0MonomialShiftBasis R hd), Fintype.card_fin]

/-- For $1 \le d$, $H^0(\mathbb{P}^1; \mathcal{E}(\Phi_d))$ vanishes. -/
theorem subsingleton_laurentH0_monomialShift (R : Type*) [CommRing R] {d : ℤ} (hd : 1 ≤ d) :
    Subsingleton (laurentH0 (monomialShift R d)) := by
  rw [subsingleton_laurentH0_iff_injective_posTransition, ← LinearMap.ker_eq_bot, eq_bot_iff]
  intro u hu; rw [Submodule.mem_bot]; ext n; by_cases hn : n < 0
  · exact (mem_posChartSubmodule_iff R R).mp u.2 n hn
  · have hpos : 0 < n + d := by omega
    have hker := congrArg (fun x : strictPosSubmodule R R ↦ (x : ℤ →₀ R) (n + d))
      (LinearMap.mem_ker.mp hu)
    simpa only [posTransition_apply, coe_projStrictPos_apply, hpos, ↓reduceIte,
      monomialShift_apply, add_sub_cancel_right, Submodule.coe_zero,
      Finsupp.zero_apply] using hker

/-- Positive monomial obstruction index subtype $\{k \in \mathbb{Z} \mid 0 < k < d\}$. -/
abbrev MonomialObstructionIdx (d : ℤ) : Type := {k : ℤ // 0 < k ∧ k < d}

/-- Equivalence between `Finset.Ioo 0 d` and `MonomialObstructionIdx d`. -/
def monomialObstructionIdxEquivIoo (d : ℤ) : Finset.Ioo 0 d ≃ MonomialObstructionIdx d where
  toFun k := ⟨k.1, Finset.mem_Ioo.mp k.2⟩
  invFun k := ⟨k.1, Finset.mem_Ioo.mpr k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite index instance on `MonomialObstructionIdx d`. -/
instance instFintypeMonomialObstructionIdx (d : ℤ) : Fintype (MonomialObstructionIdx d) :=
  Fintype.ofEquiv _ (monomialObstructionIdxEquivIoo d)

/-- Cardinality of `MonomialObstructionIdx d` equals `(d - 1).toNat`. -/
theorem card_monomialObstructionIdx (d : ℤ) :
    Fintype.card (MonomialObstructionIdx d) = (d - 1).toNat := by
  rw [Fintype.card_congr (monomialObstructionIdxEquivIoo d).symm, Fintype.card_coe,
    Int.card_Ioo, sub_zero]

/-- `R`-linear projection onto monomial obstruction modes $0 < k < d$. -/
noncomputable def projMonomialObs (R : Type*) [CommRing R] (d : ℤ) :
    (ℤ →₀ R) →ₗ[R] (MonomialObstructionIdx d →₀ R) :=
  (Finsupp.linearEquivFunOnFinite R R (MonomialObstructionIdx d)).symm.toLinearMap.comp
    (LinearMap.pi fun k ↦ Finsupp.lapply k.1)

@[simp]
lemma projMonomialObs_apply (R : Type*) [CommRing R] (d : ℤ) (f : ℤ →₀ R)
    (k : MonomialObstructionIdx d) : projMonomialObs R d f k = f k.1 := rfl

/-- `R`-linear inclusion of monomial obstruction modes $0 < k < d$ into `ℤ →₀ R`. -/
noncomputable def liftMonomialObs (R : Type*) [CommRing R] (d : ℤ) :
    (MonomialObstructionIdx d →₀ R) →ₗ[R] (ℤ →₀ R) :=
  Finsupp.lsum R fun k : MonomialObstructionIdx d ↦ Finsupp.lsingle k.1

private lemma liftMonomialObs_apply (R : Type*) [CommRing R] (d : ℤ)
    (w : MonomialObstructionIdx d →₀ R) (m : ℤ) :
    liftMonomialObs R d w m = if hm : 0 < m ∧ m < d then w ⟨m, hm⟩ else 0 := by
  by_cases hm : 0 < m ∧ m < d
  · rw [dite_eq_left_of_eq_true (eq_true hm)]
    have hlin : (Finsupp.lapply (R := R) m).comp (liftMonomialObs R d) =
        Finsupp.lapply ⟨m, hm⟩ := by
      refine Finsupp.lhom_ext' fun ⟨k₀, hk₀⟩ ↦ LinearMap.ext fun r ↦ ?_
      dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, liftMonomialObs]
      rw [Finsupp.lsingle_apply, Finsupp.lsum_single]
      by_cases hk : k₀ = m <;> simp_all
    simpa only [LinearMap.comp_apply, Finsupp.lapply_apply] using LinearMap.congr_fun hlin w
  · rw [dite_eq_right_of_eq_false (eq_false hm)]
    have hlin : (Finsupp.lapply (R := R) m).comp (liftMonomialObs R d) = 0 := by
      refine Finsupp.lhom_ext' fun ⟨k₀, hk₀⟩ ↦ LinearMap.ext fun r ↦ ?_
      dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, liftMonomialObs,
        LinearMap.zero_apply]
      rw [Finsupp.lsingle_apply, Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.single_apply]
      exact ite_eq_right_iff.mpr fun hEq ↦ False.elim (hm (hEq ▸ hk₀))
    simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hlin w

/-- Explicit `R`-linear isomorphism $H^1(\mathbb{P}^1; \mathcal{E}(\Phi_d)) \simeq
\bigoplus_{0 < k < d} R z^k$. -/
noncomputable def laurentH1MonomialShiftEquiv (R : Type*) [CommRing R] (d : ℤ) :
    laurentH1 (monomialShift R d) ≃ₗ[R] (MonomialObstructionIdx d →₀ R) :=
  (cokerPosEquivLaurentH1 (monomialShift R d)).symm.trans
    (LinearEquiv.ofLinearMap
      (Submodule.liftQ (LinearMap.range (posTransition (monomialShift R d)))
        ((projMonomialObs R d).comp (strictPosSubmodule R R).subtype)
        (by
          rintro _ ⟨s₀, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨k, hk0, hkd⟩
          simp only [LinearMap.comp_apply, Submodule.subtype_apply, projMonomialObs_apply,
            Finsupp.zero_apply, posTransition_apply, coe_projStrictPos_apply, hk0, ↓reduceIte,
            monomialShift_apply]
          exact (mem_posChartSubmodule_iff R R).mp s₀.2 (k - d) (by omega)))
      ((Submodule.mkQ (LinearMap.range (posTransition (monomialShift R d)))).comp
        ((projStrictPos R R).comp (liftMonomialObs R d)))
      (by
        refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext fun r ↦ ?_; ext j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
          Submodule.mkQ_apply, Submodule.subtype_apply, projMonomialObs_apply,
          coe_projStrictPos_apply, j.2.1, ↓reduceIte, liftMonomialObs_apply, j.2]
        rfl)
      (LinearMap.ext fun q ↦ by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
          Submodule.mkQ_apply, Submodule.subtype_apply, Submodule.Quotient.eq]
        let rem := projStrictPos R R (liftMonomialObs R d (projMonomialObs R d g) - g)
        have hrem : ∀ m : ℤ, m < d → (rem : ℤ →₀ R) m = 0 := fun m hmd ↦ by
          rw [coe_projStrictPos_apply]; by_cases hm0 : 0 < m
          · have hmem : 0 < m ∧ m < d := ⟨hm0, hmd⟩
            simp [hm0, liftMonomialObs_apply, hmem]
          · simp [hm0]
        have hs₀ : Finsupp.domCongr (intAddRightEquiv (-d)) (rem : ℤ →₀ R) ∈
            posChartSubmodule R R :=
          (mem_posChartSubmodule_iff R R).mpr fun n hn ↦ hrem (n - -d) (by omega)
        refine ⟨⟨Finsupp.domCongr (intAddRightEquiv (-d)) (rem : ℤ →₀ R), hs₀⟩, Subtype.ext ?_⟩
        ext m; rw [posTransition_apply, coe_projStrictPos_apply, monomialShift_apply]
        change (if 0 < m then (rem : ℤ →₀ R) (m - d - -d) else 0) = _
        have hmd : m - d - -d = m := by omega
        rw [hmd]; by_cases hm : 0 < m <;>
          [simp [hm, rem]; simp [hm, (mem_strictPosSubmodule_iff R R).mp g.2 m (not_lt.mp hm)]]) :
      (strictPosSubmodule R R ⧸ LinearMap.range (posTransition (monomialShift R d))) ≃ₗ[R]
        (MonomialObstructionIdx d →₀ R))

@[simp]
lemma laurentH1MonomialShiftEquiv_mk (R : Type*) [CommRing R] (d : ℤ) (f : ℤ →₀ R)
    (k : MonomialObstructionIdx d) :
    laurentH1MonomialShiftEquiv R d (Submodule.Quotient.mk f) k = f k.1 := by
  simp [laurentH1MonomialShiftEquiv, k.2.1]

/-- Explicit free `R`-basis $\{[z^k] \mid 0 < k < d\}$ of $H^1(\mathcal{E}(\Phi_d))$. -/
noncomputable def laurentH1MonomialShiftBasis (R : Type*) [CommRing R] (d : ℤ) :
    Module.Basis (MonomialObstructionIdx d) R (laurentH1 (monomialShift R d)) :=
  Module.Basis.ofRepr (laurentH1MonomialShiftEquiv R d)

/-- Over nontrivial `R`, $\mathrm{finrank}_R H^1(\mathcal{E}(\Phi_d)) = \max(0, d - 1)$. -/
theorem finrank_laurentH1_monomialShift (R : Type*) [CommRing R] [Nontrivial R] (d : ℤ) :
    Module.finrank R (laurentH1 (monomialShift R d)) = (d - 1).toNat := by
  rw [Module.finrank_eq_card_basis (laurentH1MonomialShiftBasis R d), card_monomialObstructionIdx]

end MonomialShift

/-! ### 3. Diagonal Weight Bundles on $V_1 = A \to_0 R$ -/

section Diagonal

/-- Underlying `R`-linear map of the diagonal Laurent shift $z^n e_\alpha \mapsto z^{n+d(\alpha)}
e_\alpha$. -/
noncomputable def diagShiftRaw (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    (ℤ →₀ (A →₀ R)) →ₗ[R] (ℤ →₀ (A →₀ R)) :=
  Finsupp.lsum R fun n : ℤ ↦ Finsupp.lsum R fun α : A ↦
    (Finsupp.lsingle (n + d α)).comp (Finsupp.lsingle α)

private lemma diagShiftRaw_single (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (n : ℤ) (α : A) (r : R) :
    diagShiftRaw R d (Finsupp.single n (Finsupp.single α r)) =
      Finsupp.single (n + d α) (Finsupp.single α r) := by
  dsimp only [diagShiftRaw]; rw [Finsupp.lsum_single, Finsupp.lsum_single]; rfl

lemma diagShiftRaw_comp_neg (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    (diagShiftRaw R (-d)).comp (diagShiftRaw R d) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun n ↦ Finsupp.lhom_ext' fun α ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply, diagShiftRaw_single,
    Pi.neg_apply, add_neg_cancel_right]

/-- Diagonal Laurent shift automorphism $z^n e_\alpha \mapsto z^{n + d(\alpha)} e_\alpha$. -/
noncomputable def diagShiftEquiv (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    (ℤ →₀ (A →₀ R)) ≃ₗ[R] (ℤ →₀ (A →₀ R)) :=
  LinearEquiv.ofLinearMap (diagShiftRaw R d) (diagShiftRaw R (-d))
    (by simpa only [neg_neg] using diagShiftRaw_comp_neg R (-d))
    (diagShiftRaw_comp_neg R d)

@[simp, grind =]
lemma diagShiftEquiv_apply (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (f : ℤ →₀ (A →₀ R)) (m : ℤ) (α : A) :
    diagShiftEquiv R d f m α = f (m - d α) α := by
  classical
  have hlin : ((Finsupp.lapply (R := R) α).comp (Finsupp.lapply m)).comp (diagShiftRaw R d) =
      (Finsupp.lapply α).comp (Finsupp.lapply (m - d α)) := by
    refine Finsupp.lhom_ext' fun n ↦ Finsupp.lhom_ext' fun β ↦ LinearMap.ext fun r ↦ ?_
    dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply]
    rw [diagShiftRaw_single]
    by_cases hβ : β = α
    · subst hβ; by_cases hm : n = m - d β
      · subst hm; simp [sub_add_cancel]
      · have h2 : n + d β ≠ m := by omega
        simp [hm, h2]
    · simp only [Finsupp.single_apply]; split_ifs <;> simp [hβ]
  simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, diagShiftEquiv,
    LinearEquiv.coe_ofLinearMap] using LinearMap.congr_fun hlin f

@[simp]
lemma diagShiftEquiv_symm (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    (diagShiftEquiv R d).symm = diagShiftEquiv R (-d) := by
  ext f m α; simp [diagShiftEquiv]

/-- Diagonal weight transition map $A(z)(e_\alpha) = z^{d(\alpha)} e_\alpha$ on $A \to_0 R$. -/
noncomputable def diagonalTransition (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    posChartSubmodule R (A →₀ R) →ₗ[R] (ℤ →₀ (A →₀ R)) :=
  (diagShiftEquiv R d).toLinearMap.comp (posChartSubmodule R (A →₀ R)).subtype

lemma diagonalTransition_def (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    diagonalTransition R d =
      (diagShiftEquiv R d).toLinearMap.comp (posChartSubmodule R (A →₀ R)).subtype := rfl

@[simp, grind =]
lemma diagonalTransition_apply (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (u : posChartSubmodule R (A →₀ R)) (m : ℤ) (α : A) :
    diagonalTransition R d u m α = (u : ℤ →₀ (A →₀ R)) (m - d α) α :=
  diagShiftEquiv_apply R d u.1 m α

/-- Positive obstruction mode index type $\{(\alpha, k) \in A \times \mathbb{Z} \mid
0 < k < d(\alpha)\}$ for a diagonal weight `d : A → ℤ`. -/
abbrev LaurentObstructionIdx {A : Type*} (d : A → ℤ) : Type _ :=
  {p : A × ℤ // 0 < p.2 ∧ p.2 < d p.1}

/-- Equivalence between `Σ α : A, Finset.Ioo 0 (d α)` and `LaurentObstructionIdx d`. -/
def laurentObstructionIdxEquivSigma {A : Type*} (d : A → ℤ) :
    (Σ α : A, Finset.Ioo 0 (d α)) ≃ LaurentObstructionIdx d where
  toFun s := ⟨(s.1, s.2.1), Finset.mem_Ioo.mp s.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, Finset.mem_Ioo.mpr p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite index instance on `LaurentObstructionIdx d` when `A` is finite. -/
instance instFintypeLaurentObstructionIdx {A : Type*} [Fintype A] (d : A → ℤ) :
    Fintype (LaurentObstructionIdx d) := Fintype.ofEquiv _ (laurentObstructionIdxEquivSigma d)

/-- Cardinality formula $\#\mathrm{LaurentObstructionIdx}(d) = \sum_{\alpha \in A}
\max(0, d(\alpha) - 1)$. -/
theorem card_laurentObstructionIdx {A : Type*} [Fintype A] (d : A → ℤ) :
    Fintype.card (LaurentObstructionIdx d) = ∑ α : A, (d α - 1).toNat := by
  rw [Fintype.card_congr (laurentObstructionIdxEquivSigma d).symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Fintype.card_coe, Int.card_Ioo, sub_zero]

/-- Canonical `R`-linear projection onto positive obstruction modes $0 < k < d(\alpha)$. -/
noncomputable def projDiagObs (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    (ℤ →₀ (A →₀ R)) →ₗ[R] (LaurentObstructionIdx d →₀ R) :=
  Finsupp.lsum R fun k : ℤ ↦ Finsupp.lsum R fun α : A ↦
    if hk : 0 < k ∧ k < d α then Finsupp.lsingle (⟨(α, k), hk⟩ : LaurentObstructionIdx d) else 0

lemma projDiagObs_def (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    projDiagObs R d = Finsupp.lsum R fun k : ℤ ↦ Finsupp.lsum R fun α : A ↦
      if hk : 0 < k ∧ k < d α then
        Finsupp.lsingle (⟨(α, k), hk⟩ : LaurentObstructionIdx d)
      else 0 := rfl

@[simp, grind =]
lemma projDiagObs_apply (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (f : ℤ →₀ (A →₀ R)) (idx : LaurentObstructionIdx d) :
    projDiagObs R d f idx = f idx.1.2 idx.1.1 := by
  classical
  rcases idx with ⟨⟨α₀, k₀⟩, hk₀⟩; dsimp only at hk₀
  have hlin : (Finsupp.lapply (R := R) (⟨(α₀, k₀), hk₀⟩ : LaurentObstructionIdx d)).comp
      (projDiagObs R d) = (Finsupp.lapply α₀).comp (Finsupp.lapply k₀) := by
    refine Finsupp.lhom_ext' fun k ↦ Finsupp.lhom_ext' fun α ↦ LinearMap.ext fun r ↦ ?_
    dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply, projDiagObs]
    rw [Finsupp.lsum_single, Finsupp.lsum_single]
    by_cases hk : 0 < k ∧ k < d α
    · rw [dite_eq_left_of_eq_true (eq_true hk), Finsupp.lsingle_apply]
      by_cases h1 : k = k₀ <;> by_cases h2 : α = α₀ <;> simp_all
    · rw [dite_eq_right_of_eq_false (eq_false hk), LinearMap.zero_apply, Finsupp.zero_apply]
      simp only [Finsupp.single_apply]
      by_cases h1 : k = k₀
      · subst h1; simp only [↓reduceIte, Finsupp.single_apply]
        exact (ite_eq_right_iff.mpr fun h2 : α = α₀ ↦ False.elim (hk (h2 ▸ hk₀))).symm
      · simp [h1]
  simpa only [LinearMap.comp_apply, Finsupp.lapply_apply] using LinearMap.congr_fun hlin f

/-- Canonical `R`-linear inclusion of obstruction modes into `ℤ →₀ (A →₀ R)`. -/
noncomputable def liftDiagObs (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    (LaurentObstructionIdx d →₀ R) →ₗ[R] (ℤ →₀ (A →₀ R)) :=
  Finsupp.lsum R fun idx : LaurentObstructionIdx d ↦
    (Finsupp.lsingle idx.1.2).comp (Finsupp.lsingle idx.1.1)

lemma liftDiagObs_def (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    liftDiagObs R d = Finsupp.lsum R fun idx : LaurentObstructionIdx d ↦
      (Finsupp.lsingle idx.1.2).comp (Finsupp.lsingle idx.1.1) := rfl

@[simp]
lemma liftDiagObs_single (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (idx : LaurentObstructionIdx d) (r : R) :
    liftDiagObs R d (Finsupp.single idx r) =
      Finsupp.single idx.1.2 (Finsupp.single idx.1.1 r) := by
  dsimp only [liftDiagObs]; rw [Finsupp.lsum_single]; rfl

@[simp, grind =]
lemma liftDiagObs_apply (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (w : LaurentObstructionIdx d →₀ R) (k : ℤ) (α : A) :
    liftDiagObs R d w k α = if hk : 0 < k ∧ k < d α then w ⟨(α, k), hk⟩ else 0 := by
  classical
  by_cases hk : 0 < k ∧ k < d α
  · rw [dite_eq_left_of_eq_true (eq_true hk)]
    have hlin : ((Finsupp.lapply (R := R) α).comp (Finsupp.lapply k)).comp (liftDiagObs R d) =
        Finsupp.lapply ⟨(α, k), hk⟩ := by
      refine Finsupp.lhom_ext' fun ⟨⟨α₀, k₀⟩, hk₀⟩ ↦ LinearMap.ext fun r ↦ ?_
      dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply] at hk₀ ⊢
      rw [liftDiagObs_single]
      by_cases h1 : k₀ = k <;> by_cases h2 : α₀ = α <;> simp_all
    simpa only [LinearMap.comp_apply, Finsupp.lapply_apply] using LinearMap.congr_fun hlin w
  · rw [dite_eq_right_of_eq_false (eq_false hk)]
    have hlin : ((Finsupp.lapply (R := R) α).comp (Finsupp.lapply k)).comp (liftDiagObs R d) =
        0 := by
      refine Finsupp.lhom_ext' fun ⟨⟨α₀, k₀⟩, hk₀⟩ ↦ LinearMap.ext fun r ↦ ?_
      dsimp only [LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply,
        LinearMap.zero_apply] at hk₀ ⊢
      rw [liftDiagObs_single]
      simp only [Finsupp.single_apply]
      by_cases h1 : k₀ = k
      · subst h1; simp only [↓reduceIte, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h2 : α₀ = α ↦ False.elim (hk (h2 ▸ hk₀))
      · simp [h1]
    simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hlin w

/-- Inverse diagonal shift into `posChartSubmodule R (A →₀ R)` when all modes `< d α` vanish. -/
noncomputable def invDiagShiftPos (R : Type*) [CommRing R] {A : Type*}
    (d : A → ℤ) (rPos : strictPosSubmodule R (A →₀ R))
    (hrHigh : ∀ (m : ℤ) (α : A), m < d α → (rPos : ℤ →₀ (A →₀ R)) m α = 0) :
    posChartSubmodule R (A →₀ R) :=
  ⟨(diagShiftEquiv R d).symm (rPos : ℤ →₀ (A →₀ R)),
    (mem_posChartSubmodule_iff R (A →₀ R)).mpr fun n hn ↦ Finsupp.ext fun α ↦ by
      rw [diagShiftEquiv_symm, diagShiftEquiv_apply, Pi.neg_apply, sub_neg_eq_add,
        Finsupp.zero_apply]
      exact hrHigh (n + d α) α (by omega)⟩

@[simp]
lemma diagonalTransition_invDiagShiftPos (R : Type*) [CommRing R] {A : Type*}
    (d : A → ℤ) (rPos : strictPosSubmodule R (A →₀ R))
    (hrHigh : ∀ (m : ℤ) (α : A), m < d α → (rPos : ℤ →₀ (A →₀ R)) m α = 0) :
    diagonalTransition R d (invDiagShiftPos R d rPos hrHigh) = (rPos : ℤ →₀ (A →₀ R)) :=
  (diagShiftEquiv R d).apply_symm_apply (rPos : ℤ →₀ (A →₀ R))

/-- Explicit `R`-linear isomorphism identifying $H^1(\mathbb{P}^1; \mathcal{E}(A))$ with
`LaurentObstructionIdx d →₀ R`. -/
noncomputable def laurentH1DiagonalEquiv (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    laurentH1 (diagonalTransition R d) ≃ₗ[R] (LaurentObstructionIdx d →₀ R) :=
  (cokerPosEquivLaurentH1 (diagonalTransition R d)).symm.trans
    (LinearEquiv.ofLinearMap
      (Submodule.liftQ (LinearMap.range (posTransition (diagonalTransition R d)))
        ((projDiagObs R d).comp (strictPosSubmodule R (A →₀ R)).subtype)
        (by
          rintro _ ⟨s₀, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨⟨α, k⟩, hk0, hkd⟩
          dsimp only at hk0 hkd
          simp only [LinearMap.comp_apply, Submodule.subtype_apply, projDiagObs_apply,
            Finsupp.zero_apply, posTransition_apply, coe_projStrictPos_apply, hk0, ↓reduceIte,
            diagonalTransition_apply]
          have hs₀ := (mem_posChartSubmodule_iff R (A →₀ R)).mp s₀.2 (k - d α) (by omega)
          simp [hs₀]))
      ((Submodule.mkQ (LinearMap.range (posTransition (diagonalTransition R d)))).comp
        ((projStrictPos R (A →₀ R)).comp (liftDiagObs R d)))
      (by
        refine Finsupp.lhom_ext' fun idx ↦ LinearMap.ext fun r ↦ ?_; ext j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
          Submodule.mkQ_apply, Submodule.subtype_apply, projDiagObs_apply,
          coe_projStrictPos_apply, j.2.1, ↓reduceIte, liftDiagObs_apply, j.2]
        rfl)
      (LinearMap.ext fun q ↦ by
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
          Submodule.mkQ_apply, Submodule.subtype_apply, Submodule.Quotient.eq]
        let rem := projStrictPos R (A →₀ R) (liftDiagObs R d (projDiagObs R d g) - g)
        have hrHigh : ∀ (m : ℤ) (α : A), m < d α → (rem : ℤ →₀ (A →₀ R)) m α = 0 :=
          fun m α hmd ↦ by
            rw [coe_projStrictPos_apply]; by_cases hm0 : 0 < m
            · have hmem : 0 < m ∧ m < d α := ⟨hm0, hmd⟩
              simp [hm0, liftDiagObs_apply, hmem]
            · simp [hm0]
        refine ⟨invDiagShiftPos R d rem hrHigh, Subtype.ext (Finsupp.ext fun m ↦ ?_)⟩
        rw [posTransition_apply, diagonalTransition_invDiagShiftPos, projStrictPos_coe]
        by_cases hm : 0 < m <;> [simp [rem, hm];
          simp [rem, hm, (mem_strictPosSubmodule_iff R (A →₀ R)).mp g.2 m (not_lt.mp hm)]]) :
      (strictPosSubmodule R (A →₀ R) ⧸
          LinearMap.range (posTransition (diagonalTransition R d))) ≃ₗ[R]
        (LaurentObstructionIdx d →₀ R))

@[simp] lemma laurentH1DiagonalEquiv_mk (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (f : ℤ →₀ (A →₀ R)) (idx : LaurentObstructionIdx d) :
    laurentH1DiagonalEquiv R d (Submodule.Quotient.mk f) idx = f idx.1.2 idx.1.1 := by
  simp [laurentH1DiagonalEquiv, idx.2.1]

/-- Explicit free `R`-basis $\{[z^k e_\alpha] \mid 0 < k < d(\alpha)\}$ of
$H^1(\mathbb{P}^1; \mathcal{E}(A))$ over any commutative ring `R`. -/
noncomputable def laurentH1DiagonalBasis (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ) :
    Module.Basis (LaurentObstructionIdx d) R (laurentH1 (diagonalTransition R d)) :=
  Module.Basis.ofRepr (laurentH1DiagonalEquiv R d)

@[simp] lemma laurentH1DiagonalBasis_apply (R : Type*) [CommRing R] {A : Type*} (d : A → ℤ)
    (idx : LaurentObstructionIdx d) :
    laurentH1DiagonalBasis R d idx =
      Submodule.Quotient.mk (Finsupp.single idx.1.2 (Finsupp.single idx.1.1 (1 : R))) := by
  rw [laurentH1DiagonalBasis, Module.Basis.coe_ofRepr]
  simp only [laurentH1DiagonalEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.comp_apply, Submodule.mkQ_apply, cokerPosEquivLaurentH1_mk, liftDiagObs_single]
  have hmem := single_mem_strictPosSubmodule R (A →₀ R) idx.2.1 (Finsupp.single idx.1.1 (1 : R))
  exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (cechDiff (diagonalTransition R d))))
    (congrArg Subtype.val (projStrictPos_coe R (A →₀ R) ⟨_, hmem⟩))

/-- Over nontrivial `R` and finite `A`, $\mathrm{finrank}_R H^1(\mathcal{E}(A)) =
\#\mathrm{LaurentObstructionIdx}(d)$. -/
theorem finrank_laurentH1_diagonalTransition (R : Type*) [CommRing R] [Nontrivial R]
    {A : Type*} [Fintype A] (d : A → ℤ) :
    Module.finrank R (laurentH1 (diagonalTransition R d)) =
      Fintype.card (LaurentObstructionIdx d) :=
  Module.finrank_eq_card_basis (laurentH1DiagonalBasis R d)

end Diagonal

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Bool` over `ℤ` -/

section Witnesses

/-- Mixed diagonal weight `false ↦ 3`, `true ↦ -1` on the nontrivial carrier `Bool`. -/
def boolMixedWeight : Bool → ℤ
  | false => 3
  | true => -1

@[simp, grind =] lemma boolMixedWeight_false : boolMixedWeight false = 3 := rfl

@[simp, grind =] lemma boolMixedWeight_true : boolMixedWeight true = -1 := rfl

/-- `boolMixedWeight` has exactly two positive obstruction modes (`(false, 1)` and `(false, 2)`). -/
theorem card_laurentObstructionIdx_boolMixedWeight :
    Fintype.card (LaurentObstructionIdx boolMixedWeight) = 2 := by
  rw [card_laurentObstructionIdx, Fintype.sum_bool]; rfl

/-- Over `ℤ` on `Bool`, $H^1(\mathbb{P}^1; \mathcal{E}(\mathrm{boolMixedWeight}))$ has rank `2`. -/
theorem finrank_laurentH1_boolMixedWeight :
    Module.finrank ℤ (laurentH1 (diagonalTransition ℤ boolMixedWeight)) = 2 := by
  rw [finrank_laurentH1_diagonalTransition, card_laurentObstructionIdx_boolMixedWeight]

/-- Over `ℤ`, $\mathcal{O}(1) = \mathcal{E}(\Phi_{-1})$ has $H^1 = 0$ and rank-`2` $H^0$. -/
theorem finrank_laurentH0_monomialShift_int_negOne :
    Module.finrank ℤ (laurentH0 (monomialShift ℤ (-1))) = 2 ∧
      Subsingleton (laurentH1 (monomialShift ℤ (-1))) :=
  ⟨by rw [finrank_laurentH0_monomialShift ℤ (by omega)]; rfl,
    subsingleton_laurentH1_monomialShift ℤ (by omega)⟩

end Witnesses

end AlgebraicGeometry.LaurentBundle
