module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelEisenstein.QuasiSplitUnitary
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Siegel Eisenstein Series, Weil Convergence, and Fourier Rank Stratification

This module develops degenerate principal series representations, Siegel Eisenstein series and
their Bruhat cell decomposition, Weil convergence bounds (with concrete $n = 1$ lattice and upper
half-plane summability), Hermitian rank strata, global-to-local Whittaker factorization,
unramified rank-1 Siegel polynomials, and the Siegel intertwining operator with its $n = 1$
constant term identity. All theorems are proved unconditionally from standard Lean axioms.

## Main declarations

* **Degenerate principal series and Siegel Eisenstein series**: `siegelFactor`, `SiegelSection`,
  `siegelPrincipalSeriesRep`, `leftCosetSetoid`, `ParabolicCoset`, `eisensteinCosetTerm`,
  `siegelEisensteinSeries`, `cosetRank`, `siegelEisensteinBruhatCell`,
  `siegelEisensteinSeries_eq_sum_bruhatCells`.
* **Weil convergence bounds**: `summable_height_rpow_of_shell_bound`,
  `weilConvergence_summable_norm`, `weilConvergence_summable`,
  `weilConvergence_tendstoUniformlyOn`, `summable_latticeEisenstein_one_norm`,
  `summable_latticeEisenstein_one`, `summable_upperHalfPlaneEisenstein_one`.
* **Hermitian rank strata and Whittaker factorization**: `hermitianRankStratum`,
  `hermitianRankStratum_iUnion`, `hermitianRankStratum_pairwiseDisjoint`, `hermCongruence_rank`,
  `siegelFourierCoeff`, `siegelFourierCoeff_eq_zero_of_nontrivial_char`,
  `whittakerIntegral_prod_factorization`, `whittakerIntegral_pi_factorization`.
* **Unramified Siegel polynomials and intertwining**: `siegelNormalizingFactor`, `siegelPolyOne`,
  `whittakerOne_shellSum_eq_siegelPoly`, `whittakerOne_unramified_eq_siegelPoly`,
  `siegelIntertwiningOp`, `siegelIntertwiningOp_left_mul`, `constantTermOne_eq_add_intertwining`.

## References

* Daniel Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997
  (DOI: `10.1017/cbo9780511609572`).
* Stephen S. Kudla and Stephen Rallis, *Degenerate principal series and invariant distributions*,
  1990 (DOI: `10.1007/bf02764727`).
* Stephen S. Kudla and Stephen Rallis, *A Regularized Siegel-Weil Formula: The First Term Identity*,
  1994 (DOI: `10.2307/2118540`).
* Atsushi Ichino, *A regularized Siegel-Weil formula for unitary groups*, 2004
  (DOI: `10.1007/s00209-003-0580-5`).
-/

public section

open MeasureTheory
open scoped Matrix

namespace PaperLib.UnitarySiegelEisenstein

/-! ### Section 1: Degenerate Principal Series, Siegel Eisenstein Series, and Weil Convergence -/

section DegeneratePrincipalSeries

variable {G : Type*} [Group G] (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)

/-- The parabolic induction factor $\chi(p)\,|\nu(p)|^{s + n/2}$ for $I_n(s, \chi)$. -/
noncomputable def siegelFactor (p : P) : ℂ :=
  (χ p : ℂ) * (((|(ν p : ℝ)| : ℝ) : ℂ) ^ (s + (n : ℂ) / 2))

theorem siegelFactor_def (p : P) :
    siegelFactor P χ ν n s p = (χ p : ℂ) * (((|(ν p : ℝ)| : ℝ) : ℂ) ^ (s + (n : ℂ) / 2)) := by rfl

@[simp] theorem siegelFactor_one : siegelFactor P χ ν n s 1 = 1 := by
  simp [siegelFactor_def]

theorem siegelFactor_mul (p₁ p₂ : P) :
    siegelFactor P χ ν n s (p₁ * p₂) =
      siegelFactor P χ ν n s p₁ * siegelFactor P χ ν n s p₂ := by
  simp only [siegelFactor_def, map_mul, Units.val_mul, abs_mul, Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  ring

variable (G)

/-- The degenerate principal series space $I_n(s, \chi)$ of functions $f : G \to \mathbb{C}$
transforming on the left by `siegelFactor P χ ν n s`. -/
noncomputable def SiegelSection : Submodule ℂ (G → ℂ) where
  carrier := { f | ∀ (p : P) (g : G), f ((p : G) * g) = siegelFactor P χ ν n s p * f g }
  zero_mem' := by intro p g; simp
  add_mem' := by
    intro f₁ f₂ h₁ h₂ p g
    simp [Pi.add_apply, h₁ p g, h₂ p g, mul_add]
  smul_mem' := by
    intro c f hf p g
    simp only [Pi.smul_apply, smul_eq_mul, hf p g]
    ring

@[grind =] theorem mem_siegelSection_iff {f : G → ℂ} :
    f ∈ SiegelSection G P χ ν n s ↔
      ∀ (p : P) (g : G), f ((p : G) * g) = siegelFactor P χ ν n s p * f g := by rfl

/-- Right-translation action of $G$ on the degenerate principal series $I_n(s, \chi)$. -/
noncomputable def siegelPrincipalSeriesRep :
    Representation ℂ G (SiegelSection G P χ ν n s) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun x => f.1 (x * g),
          (mem_siegelSection_iff G P χ ν n s).mpr (fun p x => by
            rw [mul_assoc, (mem_siegelSection_iff G P χ ν n s).mp f.2 p (x * g)])⟩
      map_add' := fun f₁ f₂ => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  map_one' := by
    ext f x; simp
  map_mul' g₁ g₂ := by
    ext f x
    change f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
    rw [mul_assoc]

@[simp] theorem siegelPrincipalSeriesRep_apply (g : G) (f : SiegelSection G P χ ν n s) (x : G) :
    ((siegelPrincipalSeriesRep G P χ ν n s g f : SiegelSection G P χ ν n s) : G → ℂ) x =
      (f : G → ℂ) (x * g) := by rfl

/-- If $\chi$ and $|\nu|$ are trivial on a subgroup $P_\Gamma \le P \cap \Gamma$, every section
$f \in I_n(s, \chi)$ is left $P_\Gamma$-invariant. -/
theorem siegelSection_left_inv_of_trivial {Γ : Subgroup G} {P_Γ : Subgroup Γ}
    (hsub : ∀ p : P_Γ, ((p : Γ) : G) ∈ P)
    (hχ : ∀ p : P_Γ, χ ⟨((p : Γ) : G), hsub p⟩ = 1)
    (hν : ∀ p : P_Γ, |(ν ⟨((p : Γ) : G), hsub p⟩ : ℝ)| = 1)
    {f : G → ℂ} (hf : f ∈ SiegelSection G P χ ν n s) (p : P_Γ) (g : G) :
    f (((p : Γ) : G) * g) = f g := by
  have h := (mem_siegelSection_iff G P χ ν n s).mp hf ⟨((p : Γ) : G), hsub p⟩ g
  simpa [siegelFactor_def, hχ p, hν p] using h

end DegeneratePrincipalSeries

section EisensteinSeries

variable {G : Type*} [Group G] {Γ : Subgroup G} (P_Γ : Subgroup Γ)

/-- Left-coset equivalence relation
$\gamma_1 \sim \gamma_2 \iff \gamma_2 \gamma_1^{-1} \in P_\Gamma$
defining the coset space $P_\Gamma \backslash \Gamma$. -/
def leftCosetSetoid : Setoid Γ where
  r γ₁ γ₂ := γ₂ * γ₁⁻¹ ∈ P_Γ
  iseqv :=
    { refl := fun γ => by simp
      symm := fun {γ₁ γ₂} h => by
        have hinv := P_Γ.inv_mem h
        simpa [mul_inv_rev] using hinv
      trans := fun {γ₁ γ₂ γ₃} h₁₂ h₂₃ => by
        have hmul := P_Γ.mul_mem h₂₃ h₁₂
        simpa [mul_assoc] using hmul }

/-- The left-coset space $P_\Gamma \backslash \Gamma$. -/
abbrev ParabolicCoset : Type _ := Quotient (leftCosetSetoid P_Γ)

/-- Right multiplication by $\delta \in \Gamma$ as a bijection on $P_\Gamma \backslash \Gamma$. -/
def parabolicCosetRightMulEquiv (δ : Γ) : ParabolicCoset P_Γ ≃ ParabolicCoset P_Γ where
  toFun := Quotient.map (· * δ) (by
    intro γ₁ γ₂ h
    have h' : γ₂ * γ₁⁻¹ ∈ P_Γ := h
    change (γ₂ * δ) * (γ₁ * δ)⁻¹ ∈ P_Γ
    simpa [mul_inv_rev, mul_assoc] using h')
  invFun := Quotient.map (· * δ⁻¹) (by
    intro γ₁ γ₂ h
    have h' : γ₂ * γ₁⁻¹ ∈ P_Γ := h
    change (γ₂ * δ⁻¹) * (γ₁ * δ⁻¹)⁻¹ ∈ P_Γ
    simpa [mul_inv_rev, mul_assoc] using h')
  left_inv := by
    intro c; refine Quotient.inductionOn c (fun γ => ?_)
    change Quotient.mk (leftCosetSetoid P_Γ) (γ * δ * δ⁻¹) = Quotient.mk _ γ
    simp
  right_inv := by
    intro c; refine Quotient.inductionOn c (fun γ => ?_)
    change Quotient.mk (leftCosetSetoid P_Γ) (γ * δ⁻¹ * δ) = Quotient.mk _ γ
    simp

/-- Well-defined Eisenstein summand $c \mapsto f(\gamma g)$ on $P_\Gamma \backslash \Gamma$. -/
def eisensteinCosetTerm (f : G → ℂ)
    (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (g : G) :
    ParabolicCoset P_Γ → ℂ :=
  Quotient.lift (fun γ : Γ => f ((γ : G) * g)) (by
    intro γ₁ γ₂ h
    have hEq : γ₂ = (⟨γ₂ * γ₁⁻¹, h⟩ : P_Γ).1 * γ₁ := by simp
    calc f ((γ₁ : G) * g)
        = f (((⟨γ₂ * γ₁⁻¹, h⟩ : P_Γ).1 : G) * ((γ₁ : G) * g)) := (hf ⟨γ₂ * γ₁⁻¹, h⟩ _).symm
      _ = f ((γ₂ : G) * g) := by
          rw [← mul_assoc]
          congr 2
          simp)

@[simp] theorem eisensteinCosetTerm_mk (f : G → ℂ)
    (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (g : G) (γ : Γ) :
    eisensteinCosetTerm P_Γ f hf g (Quotient.mk (leftCosetSetoid P_Γ) γ) = f ((γ : G) * g) := by
  rfl

/-- The Siegel Eisenstein series
$E(g, f) = \sum_{\gamma \in P_\Gamma \backslash \Gamma} f(\gamma g)$. -/
noncomputable def siegelEisensteinSeries (f : G → ℂ)
    (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (g : G) : ℂ :=
  ∑' c : ParabolicCoset P_Γ, eisensteinCosetTerm P_Γ f hf g c

theorem siegelEisensteinSeries_def (f : G → ℂ)
    (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (g : G) :
    siegelEisensteinSeries P_Γ f hf g =
      ∑' c : ParabolicCoset P_Γ, eisensteinCosetTerm P_Γ f hf g c := by rfl

/-- Left $\Gamma$-invariance of the Siegel Eisenstein series: $E(\delta g, f) = E(g, f)$
for all $\delta \in \Gamma$. -/
theorem siegelEisensteinSeries_left_mul (f : G → ℂ)
    (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (δ : Γ) (g : G) :
    siegelEisensteinSeries P_Γ f hf ((δ : G) * g) = siegelEisensteinSeries P_Γ f hf g := by
  rw [siegelEisensteinSeries_def, siegelEisensteinSeries_def]
  have hcomp : (fun c : ParabolicCoset P_Γ => eisensteinCosetTerm P_Γ f hf ((δ : G) * g) c) =
      (fun c => eisensteinCosetTerm P_Γ f hf g (parabolicCosetRightMulEquiv P_Γ δ c)) := by
    funext c
    refine Quotient.inductionOn c (fun γ => ?_)
    change f ((γ : G) * ((δ : G) * g)) = f (((γ * δ : Γ) : G) * g)
    simp [mul_assoc]
  rw [hcomp]
  exact Equiv.tsum_eq (parabolicCosetRightMulEquiv P_Γ δ) (eisensteinCosetTerm P_Γ f hf g)

/-- Additivity of the Siegel Eisenstein series in the section $f$. -/
theorem siegelEisensteinSeries_add {f₁ f₂ : G → ℂ}
    (hf₁ : ∀ (p : P_Γ) (g : G), f₁ (((p : Γ) : G) * g) = f₁ g)
    (hf₂ : ∀ (p : P_Γ) (g : G), f₂ (((p : Γ) : G) * g) = f₂ g)
    (g : G)
    (hs₁ : Summable (eisensteinCosetTerm P_Γ f₁ hf₁ g))
    (hs₂ : Summable (eisensteinCosetTerm P_Γ f₂ hf₂ g)) :
    siegelEisensteinSeries P_Γ (f₁ + f₂)
        (fun p x => by simp [Pi.add_apply, hf₁ p x, hf₂ p x]) g =
      siegelEisensteinSeries P_Γ f₁ hf₁ g + siegelEisensteinSeries P_Γ f₂ hf₂ g := by
  rw [siegelEisensteinSeries_def, siegelEisensteinSeries_def, siegelEisensteinSeries_def,
    ← hs₁.tsum_add hs₂]
  congr 1
  funext c
  refine Quotient.inductionOn c (fun γ => rfl)

/-- Homogeneity of the Siegel Eisenstein series in the section $f$. -/
theorem siegelEisensteinSeries_smul (a : ℂ) {f : G → ℂ}
    (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (g : G) :
    siegelEisensteinSeries P_Γ (a • f) (fun p x => by simp [Pi.smul_apply, hf p x]) g =
      a * siegelEisensteinSeries P_Γ f hf g := by
  rw [siegelEisensteinSeries_def, siegelEisensteinSeries_def, ← tsum_mul_left]
  congr 1
  funext c
  refine Quotient.inductionOn c (fun γ => rfl)

/-- Lift of a $P_\Gamma$-left-invariant rank function on $\Gamma$ to
$P_\Gamma \backslash \Gamma$. -/
def cosetRank {n : ℕ} (rk : Γ → Fin (n + 1))
    (hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ) :
    ParabolicCoset P_Γ → Fin (n + 1) :=
  Quotient.lift rk (by
    intro γ₁ γ₂ h
    have hEq : γ₂ = (⟨γ₂ * γ₁⁻¹, h⟩ : P_Γ).1 * γ₁ := by simp
    conv_rhs => rw [hEq]
    exact (hrk ⟨γ₂ * γ₁⁻¹, h⟩ γ₁).symm)

@[simp] theorem cosetRank_mk {n : ℕ} (rk : Γ → Fin (n + 1))
    (hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ) (γ : Γ) :
    cosetRank P_Γ rk hrk (Quotient.mk (leftCosetSetoid P_Γ) γ) = rk γ := by rfl

/-- The rank-$r$ Bruhat cell subsum of the Siegel Eisenstein series. -/
noncomputable def siegelEisensteinBruhatCell {n : ℕ} (rk : Γ → Fin (n + 1))
    (hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ)
    (f : G → ℂ) (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g)
    (r : Fin (n + 1)) (g : G) : ℂ :=
  ∑' c : { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = r },
    eisensteinCosetTerm P_Γ f hf g c.1

theorem siegelEisensteinBruhatCell_def {n : ℕ} (rk : Γ → Fin (n + 1))
    (hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ)
    (f : G → ℂ) (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g)
    (r : Fin (n + 1)) (g : G) :
    siegelEisensteinBruhatCell P_Γ rk hrk f hf r g =
      ∑' c : { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = r },
        eisensteinCosetTerm P_Γ f hf g c.1 := by rfl

/-- Bruhat rank stratification of the Siegel Eisenstein series: under summability,
$E(g, f) = \sum_{r=0}^n E^{(r)}(g, f)$. -/
theorem siegelEisensteinSeries_eq_sum_bruhatCells {n : ℕ} (rk : Γ → Fin (n + 1))
    (hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ)
    (f : G → ℂ) (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g) (g : G)
    (hs : Summable (eisensteinCosetTerm P_Γ f hf g)) :
    siegelEisensteinSeries P_Γ f hf g =
      ∑ r : Fin (n + 1), siegelEisensteinBruhatCell P_Γ rk hrk f hf r g := by
  let e : (Σ r : Fin (n + 1), { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = r }) ≃
      ParabolicCoset P_Γ :=
    Equiv.sigmaFiberEquiv (cosetRank P_Γ rk hrk)
  rw [siegelEisensteinSeries_def, ← Equiv.tsum_eq e (eisensteinCosetTerm P_Γ f hf g)]
  have hsum : Summable (fun x : Σ r : Fin (n + 1),
      { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = r } =>
      eisensteinCosetTerm P_Γ f hf g (e x)) := hs.comp_injective e.injective
  rw [hsum.tsum_sigma' (fun r => hsum.comp_injective sigma_mk_injective)]
  rw [tsum_fintype]
  rfl

end EisensteinSeries

section WeilConvergence

/-- Shell-counting summability criterion: if a positive height function
$H : \mathrm{Coset} \to (0, 1]$ has polynomial shell counts
$\#\{c \mid \lfloor H(c)^{-1} \rfloor = k + 1\} \le C (k + 1)^{2n - 1}$,
then $\sum_c H(c)^{2(\mathrm{Re}(s) + n/2)} < \infty$ whenever $\mathrm{Re}(s) > n / 2$. -/
theorem summable_height_rpow_of_shell_bound {Coset : Type*} (H : Coset → ℝ) (n : ℕ) (C : ℝ)
    (_hC : 0 ≤ C) (hH_pos : ∀ c, 0 < H c) (hH_le : ∀ c, H c ≤ 1)
    (hfin : ∀ k : ℕ, { c : Coset | Nat.floor (H c)⁻¹ = k + 1 }.Finite)
    (hcard : ∀ k : ℕ, ((hfin k).toFinset.card : ℝ) ≤
      C * ((k + 1 : ℕ) : ℝ) ^ ((2 * (n : ℝ)) - 1))
    {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    Summable (fun c : Coset => (H c) ^ (2 * (s.re + (n : ℝ) / 2))) := by
  set α : ℝ := 2 * (s.re + (n : ℝ) / 2)
  have hα_pos : 0 < α := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [α]; linarith
  set p : ℝ := α - (2 * (n : ℝ) - 1)
  have hp : 1 < p := by dsimp only [p, α]; linarith
  have hpseries : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
  let shell : Coset → ℕ := fun c => Nat.floor (H c)⁻¹ - 1
  have hshell_eq : ∀ c : Coset, Nat.floor (H c)⁻¹ = shell c + 1 := by
    intro c
    have hge1 : (1 : ℝ) ≤ (H c)⁻¹ := one_le_inv₀ (hH_pos c) |>.mpr (hH_le c)
    have hfl : 1 ≤ Nat.floor (H c)⁻¹ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.floor_eq_zero.mp h0
      linarith)
    exact (Nat.sub_add_cancel hfl).symm
  have hset_eq : ∀ k : ℕ,
      { c : Coset | shell c = k } = { c : Coset | Nat.floor (H c)⁻¹ = k + 1 } := by
    intro k; ext c; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hk; rw [hshell_eq c, hk]
    · intro hk; dsimp only [shell]; omega
  let e : (Σ k : ℕ, { c : Coset // shell c = k }) ≃ Coset := Equiv.sigmaFiberEquiv shell
  suffices hsig : Summable (fun x : Σ k : ℕ, { c : Coset // shell c = k } => (H (e x)) ^ α) by
    exact (Equiv.summable_iff (f := fun c => (H c) ^ α) e).mp hsig
  have hfib_sum : ∀ k : ℕ, Summable (fun c : { c : Coset // shell c = k } => (H c.1) ^ α) := by
    intro k
    have : Finite { c : Coset // shell c = k } := (hset_eq k ▸ hfin k).to_subtype
    exact Summable.of_finite
  have htsum_bound : ∀ k : ℕ,
      (∑' c : { c : Coset // shell c = k }, (H c.1) ^ α) ≤
        C * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    intro k
    have : Fintype { c : Coset // shell c = k } := (hset_eq k ▸ hfin k).fintype
    rw [tsum_fintype]
    have hterm : ∀ c : { c : Coset // shell c = k },
        (H c.1) ^ α ≤ (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
      intro c
      have hfl : Nat.floor (H c.1)⁻¹ = k + 1 := by rw [hshell_eq c.1, c.2]
      have hle_inv : ((k + 1 : ℕ) : ℝ) ≤ (H c.1)⁻¹ := by
        rw [← hfl]; exact Nat.floor_le (inv_nonneg.mpr (hH_pos c.1).le)
      have hH_bound : H c.1 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        exact (le_inv_comm₀ (hH_pos c.1) hkpos).mpr hle_inv
      calc (H c.1) ^ α ≤ (((k + 1 : ℕ) : ℝ)⁻¹) ^ α :=
            Real.rpow_le_rpow (hH_pos c.1).le hH_bound hα_pos.le
        _ = (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := Real.inv_rpow (by positivity) α
    have hcard_eq : (Fintype.card { c : Coset // shell c = k } : ℝ) =
        ((hfin k).toFinset.card : ℝ) := by
      congr 1
      let eqv : { c : Coset // shell c = k } ≃ { c : Coset // c ∈ (hfin k).toFinset } :=
        Equiv.subtypeEquivRight (fun c => by
          rw [Set.Finite.mem_toFinset, ← hset_eq k]
          rfl)
      rw [Fintype.card_congr eqv, Fintype.card_coe]
    calc ∑ c : { c : Coset // shell c = k }, (H c.1) ^ α
        ≤ ∑ _c : { c : Coset // shell c = k }, (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ :=
          Finset.sum_le_sum (fun c _ => hterm c)
      _ = (Fintype.card { c : Coset // shell c = k } : ℝ) * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
          simp
      _ = ((hfin k).toFinset.card : ℝ) * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by rw [hcard_eq]
      _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ ((2 * (n : ℝ)) - 1)) * (((k + 1 : ℕ) : ℝ) ^ α)⁻¹ := by
          gcongr; exact hcard k
      _ = C * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
          have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [mul_assoc]; congr 1
          rw [← Real.rpow_neg hkpos.le, ← Real.rpow_neg hkpos.le, ← Real.rpow_add hkpos]
          congr 1; dsimp only [p]; ring
  have houter : Summable (fun k : ℕ => ∑' c : { c : Coset // shell c = k }, (H c.1) ^ α) :=
    Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun c => Real.rpow_nonneg (hH_pos c.1).le _))
      htsum_bound (hpseries.mul_left C)
  exact (summable_sigma_of_nonneg
    (fun x => Real.rpow_nonneg (hH_pos (e x)).le _)).mpr ⟨hfib_sum, houter⟩

/-- Weil convergence bound (norm summability) for $\mathrm{Re}(s) > n/2$. -/
theorem weilConvergence_summable_norm {Coset G : Type*} (H : Coset → ℝ) (n : ℕ) (C M : ℝ)
    (hC : 0 ≤ C) (hH_pos : ∀ c, 0 < H c) (hH_le : ∀ c, H c ≤ 1)
    (hfin : ∀ k : ℕ, { c : Coset | Nat.floor (H c)⁻¹ = k + 1 }.Finite)
    (hcard : ∀ k : ℕ, ((hfin k).toFinset.card : ℝ) ≤
      C * ((k + 1 : ℕ) : ℝ) ^ ((2 * (n : ℝ)) - 1))
    (f : ℂ → Coset → G → ℂ) (K : Set G) {s : ℂ} (hs : (n : ℝ) / 2 < s.re)
    (hbound : ∀ g ∈ K, ∀ c : Coset, ‖f s c g‖ ≤ M * (H c) ^ (2 * (s.re + (n : ℝ) / 2))) :
    ∀ g ∈ K, Summable (fun c : Coset => ‖f s c g‖) := by
  intro g hg
  have hH := summable_height_rpow_of_shell_bound H n C hC hH_pos hH_le hfin hcard hs
  exact Summable.of_nonneg_of_le (fun c => norm_nonneg _) (hbound g hg) (hH.mul_left M)

/-- Weil convergence bound (summability) for $\mathrm{Re}(s) > n/2$. -/
theorem weilConvergence_summable {Coset G : Type*} (H : Coset → ℝ) (n : ℕ) (C M : ℝ)
    (hC : 0 ≤ C) (hH_pos : ∀ c, 0 < H c) (hH_le : ∀ c, H c ≤ 1)
    (hfin : ∀ k : ℕ, { c : Coset | Nat.floor (H c)⁻¹ = k + 1 }.Finite)
    (hcard : ∀ k : ℕ, ((hfin k).toFinset.card : ℝ) ≤
      C * ((k + 1 : ℕ) : ℝ) ^ ((2 * (n : ℝ)) - 1))
    (f : ℂ → Coset → G → ℂ) (K : Set G) {s : ℂ} (hs : (n : ℝ) / 2 < s.re)
    (hbound : ∀ g ∈ K, ∀ c : Coset, ‖f s c g‖ ≤ M * (H c) ^ (2 * (s.re + (n : ℝ) / 2))) :
    ∀ g ∈ K, Summable (fun c : Coset => f s c g) :=
  fun g hg => (weilConvergence_summable_norm H n C M hC hH_pos hH_le hfin hcard f K hs hbound
    g hg).of_norm

/-- Uniform convergence on $K$ of the Siegel Eisenstein partial sums in the Weil domain
$\mathrm{Re}(s) > n/2$ via the Weierstrass M-test. -/
theorem weilConvergence_tendstoUniformlyOn {Coset G : Type*} (H : Coset → ℝ) (n : ℕ) (C M : ℝ)
    (hC : 0 ≤ C) (hH_pos : ∀ c, 0 < H c) (hH_le : ∀ c, H c ≤ 1)
    (hfin : ∀ k : ℕ, { c : Coset | Nat.floor (H c)⁻¹ = k + 1 }.Finite)
    (hcard : ∀ k : ℕ, ((hfin k).toFinset.card : ℝ) ≤
      C * ((k + 1 : ℕ) : ℝ) ^ ((2 * (n : ℝ)) - 1))
    (f : ℂ → Coset → G → ℂ) (K : Set G) {s : ℂ} (hs : (n : ℝ) / 2 < s.re)
    (hbound : ∀ g ∈ K, ∀ c : Coset, ‖f s c g‖ ≤ M * (H c) ^ (2 * (s.re + (n : ℝ) / 2))) :
    TendstoUniformlyOn (fun (t : Finset Coset) (g : G) => ∑ c ∈ t, f s c g)
      (fun g => ∑' c, f s c g) Filter.atTop K := by
  have hH := (summable_height_rpow_of_shell_bound H n C hC hH_pos hH_le hfin hcard hs).mul_left M
  exact tendstoUniformlyOn_tsum hH (fun c g hg => hbound g hg c)

private lemma int_pair_shell_finite (k : ℕ) :
    { cd : ℤ × ℤ | max cd.1.natAbs cd.2.natAbs = k + 1 }.Finite := by
  let S : Finset (ℤ × ℤ) :=
    Finset.Icc (-(k + 1 : ℤ)) (k + 1) ×ˢ Finset.Icc (-(k + 1 : ℤ)) (k + 1)
  refine S.finite_toSet.subset (fun cd hcd => ?_)
  simp only [Set.mem_ofPred_eq] at hcd
  have h1 : cd.1.natAbs ≤ k + 1 := hcd ▸ le_max_left _ _
  have h2 : cd.2.natAbs ≤ k + 1 := hcd ▸ le_max_right _ _
  have hb : ∀ z : ℤ, z.natAbs ≤ k + 1 → -(k + 1 : ℤ) ≤ z ∧ z ≤ k + 1 := by
    intro z hz
    have habs : |z| ≤ (k + 1 : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hz
    exact abs_le.mp habs
  simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_Icc]
  exact ⟨hb cd.1 h1, hb cd.2 h2⟩

private lemma int_pair_shell_card_le (k : ℕ) :
    ((int_pair_shell_finite k).toFinset.card : ℝ) ≤ 12 * ((k + 1 : ℕ) : ℝ) := by
  let m : ℤ := (k + 1 : ℕ)
  let I : Finset ℤ := Finset.Icc (-m) m
  let B : Finset ℤ := {-m, m}
  let T : Finset (ℤ × ℤ) := (B ×ˢ I) ∪ (I ×ˢ B)
  have hsub : (int_pair_shell_finite k).toFinset ⊆ T := by
    intro cd hcd
    rw [Set.Finite.mem_toFinset] at hcd
    simp only [Set.mem_ofPred_eq] at hcd
    have h1 : cd.1.natAbs ≤ k + 1 := hcd ▸ le_max_left _ _
    have h2 : cd.2.natAbs ≤ k + 1 := hcd ▸ le_max_right _ _
    have hmemI : ∀ z : ℤ, z.natAbs ≤ k + 1 → z ∈ I := by
      intro z hz
      have habs : |z| ≤ m := by
        rw [← Int.natCast_natAbs]; dsimp only [m]; exact_mod_cast hz
      exact Finset.mem_Icc.mpr (abs_le.mp habs)
    have hmemB : ∀ z : ℤ, z.natAbs = k + 1 → z ∈ B := by
      intro z hz
      have habs : |z| = m := by
        rw [← Int.natCast_natAbs]; dsimp only [m]; exact_mod_cast hz
      rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl <;> simp [B]
    have hmax : cd.1.natAbs = k + 1 ∨ cd.2.natAbs = k + 1 := by
      rcases le_total cd.1.natAbs cd.2.natAbs with h | h
      · right; rwa [max_eq_right h] at hcd
      · left; rwa [max_eq_left h] at hcd
    simp only [T, Finset.mem_union, Finset.mem_product]
    rcases hmax with h | h
    · left; exact ⟨hmemB cd.1 h, hmemI cd.2 h2⟩
    · right; exact ⟨hmemI cd.1 h1, hmemB cd.2 h⟩
  have hcardT : T.card ≤ 12 * (k + 1) := by
    have hB : B.card ≤ 2 := Finset.card_le_two
    have hI : I.card = 2 * (k + 1) + 1 := by
      simp only [I, Int.card_Icc, m]
      omega
    calc T.card ≤ (B ×ˢ I).card + (I ×ˢ B).card := Finset.card_union_le _ _
      _ = B.card * I.card + I.card * B.card := by simp [Finset.card_product]
      _ ≤ 2 * (2 * (k + 1) + 1) + (2 * (k + 1) + 1) * 2 := by
          rw [hI]; gcongr
      _ ≤ 12 * (k + 1) := by omega
  have hle : (int_pair_shell_finite k).toFinset.card ≤ 12 * (k + 1) :=
    le_trans (Finset.card_le_card hsub) hcardT
  exact_mod_cast hle

/-- Unconditional $n = 1$ lattice Eisenstein series convergence: for every $s \in \mathbb{C}$
with $\mathrm{Re}(s) > 1/2$, the norm series
$\sum_{(c, d) \in \mathbb{Z}^2 \setminus \{0\}} (c^2 + d^2)^{-(s + 1/2)}$ converges absolutely. -/
theorem summable_latticeEisenstein_one_norm {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    Summable (fun cd : ℤ × ℤ =>
      if cd = 0 then (0 : ℝ)
      else ‖(((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-(s + 1 / 2))‖) := by
  have hp : 1 < 2 * s.re := by linarith
  have hpseries : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (2 * s.re))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
  let f : ℤ × ℤ → ℝ := fun cd =>
    if cd = 0 then (0 : ℝ)
    else ‖(((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-(s + 1 / 2))‖
  let sh : ℤ × ℤ → ℕ := fun cd => max cd.1.natAbs cd.2.natAbs
  let e : (Σ m : ℕ, { cd : ℤ × ℤ // sh cd = m }) ≃ ℤ × ℤ := Equiv.sigmaFiberEquiv sh
  suffices hsig : Summable (fun x : Σ m : ℕ, { cd : ℤ × ℤ // sh cd = m } => f (e x)) by
    exact (Equiv.summable_iff (f := f) e).mp hsig
  have hfib_fin : ∀ m : ℕ, { cd : ℤ × ℤ | sh cd = m }.Finite := by
    intro m
    cases m with
    | zero =>
      refine (Set.finite_singleton (0 : ℤ × ℤ)).subset (fun cd hcd => ?_)
      simp only [Set.mem_ofPred_eq, sh, Nat.max_eq_zero_iff, Int.natAbs_eq_zero] at hcd
      exact Set.mem_singleton_iff.mpr (Prod.ext hcd.1 hcd.2)
    | succ k => exact int_pair_shell_finite k
  have hfib_sum : ∀ m : ℕ, Summable (fun cd : { cd : ℤ × ℤ // sh cd = m } => f cd.1) := by
    intro m
    have : Finite { cd : ℤ × ℤ // sh cd = m } := (hfib_fin m).to_subtype
    exact Summable.of_finite
  have hbound : ∀ k : ℕ,
      (∑' cd : { cd : ℤ × ℤ // sh cd = k + 1 }, f cd.1) ≤
        12 * (((k + 1 : ℕ) : ℝ) ^ (2 * s.re))⁻¹ := by
    intro k
    have : Fintype { cd : ℤ × ℤ // sh cd = k + 1 } := (int_pair_shell_finite k).fintype
    rw [tsum_fintype]
    have hterm : ∀ cd : { cd : ℤ × ℤ // sh cd = k + 1 },
        f cd.1 ≤ (((k + 1 : ℕ) : ℝ) ^ (2 * s.re + 1))⁻¹ := by
      intro cd
      have hne : cd.1 ≠ 0 := by
        intro h0
        have := cd.2
        simp [h0, sh] at this
      have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (cd.1.1 : ℝ) ^ 2 + (cd.1.2 : ℝ) ^ 2 := by
        have hmax : (cd.1.1.natAbs : ℝ) = ((k + 1 : ℕ) : ℝ) ∨
            (cd.1.2.natAbs : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          have hm := cd.2
          dsimp only [sh] at hm
          rcases le_total cd.1.1.natAbs cd.1.2.natAbs with h | h
          · right; exact_mod_cast (max_eq_right h).symm.trans hm
          · left; exact_mod_cast (max_eq_left h).symm.trans hm
        rcases hmax with h | h
        · have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 = (cd.1.1 : ℝ) ^ 2 := by
            rw [← h, ← Int.cast_natCast (n := cd.1.1.natAbs), ← Int.cast_pow, Int.natAbs_sq,
              Int.cast_pow]
          linarith [sq_nonneg (cd.1.2 : ℝ)]
        · have h2 : ((k + 1 : ℕ) : ℝ) ^ 2 = (cd.1.2 : ℝ) ^ 2 := by
            rw [← h, ← Int.cast_natCast (n := cd.1.2.natAbs), ← Int.cast_pow, Int.natAbs_sq,
              Int.cast_pow]
          linarith [sq_nonneg (cd.1.1 : ℝ)]
      have hpos : 0 < (cd.1.1 : ℝ) ^ 2 + (cd.1.2 : ℝ) ^ 2 := by
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      dsimp only [f]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre : (-(s + (1 : ℂ) / 2)).re = -(s.re + 1 / 2) := by
        simp [Complex.add_re, Complex.neg_re]
      rw [hre, Real.rpow_neg hpos.le]
      have hpow_le : (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s.re + 1 / 2) ≤
          ((cd.1.1 : ℝ) ^ 2 + (cd.1.2 : ℝ) ^ 2) ^ (s.re + 1 / 2) :=
        Real.rpow_le_rpow (by positivity) hsq (by linarith)
      have hpow_eq : (((k + 1 : ℕ) : ℝ) ^ 2) ^ (s.re + 1 / 2) =
          ((k + 1 : ℕ) : ℝ) ^ (2 * s.re + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [hpow_eq] at hpow_le
      exact inv_anti₀ (by positivity) hpow_le
    have hcard_eq : (Fintype.card { cd : ℤ × ℤ // sh cd = k + 1 } : ℝ) =
        ((int_pair_shell_finite k).toFinset.card : ℝ) := by
      congr 1
      let eqv : { cd : ℤ × ℤ // sh cd = k + 1 } ≃
          { cd : ℤ × ℤ // cd ∈ (int_pair_shell_finite k).toFinset } :=
        Equiv.subtypeEquivRight (fun cd => by
          rw [Set.Finite.mem_toFinset]
          rfl)
      rw [Fintype.card_congr eqv, Fintype.card_coe]
    calc ∑ cd : { cd : ℤ × ℤ // sh cd = k + 1 }, f cd.1
        ≤ ∑ _cd : { cd : ℤ × ℤ // sh cd = k + 1 }, (((k + 1 : ℕ) : ℝ) ^ (2 * s.re + 1))⁻¹ :=
          Finset.sum_le_sum (fun cd _ => hterm cd)
      _ = (Fintype.card { cd : ℤ × ℤ // sh cd = k + 1 } : ℝ) *
            (((k + 1 : ℕ) : ℝ) ^ (2 * s.re + 1))⁻¹ := by simp
      _ = ((int_pair_shell_finite k).toFinset.card : ℝ) *
            (((k + 1 : ℕ) : ℝ) ^ (2 * s.re + 1))⁻¹ := by rw [hcard_eq]
      _ ≤ (12 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ (2 * s.re + 1))⁻¹ := by
          gcongr; exact int_pair_shell_card_le k
      _ = 12 * (((k + 1 : ℕ) : ℝ) ^ (2 * s.re))⁻¹ := by
          have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [mul_assoc]; congr 1
          rw [Real.rpow_add hkpos, Real.rpow_one, mul_inv]
          field_simp
  have houter_succ : Summable (fun k : ℕ =>
      ∑' cd : { cd : ℤ × ℤ // sh cd = k + 1 }, f cd.1) :=
    Summable.of_nonneg_of_le
      (fun k => tsum_nonneg (fun cd => by dsimp only [f]; split_ifs <;> positivity))
      hbound (hpseries.mul_left 12)
  have houter : Summable (fun m : ℕ => ∑' cd : { cd : ℤ × ℤ // sh cd = m }, f cd.1) :=
    (summable_nat_add_iff 1).mp houter_succ
  exact (summable_sigma_of_nonneg
    (fun x => by dsimp only [f]; split_ifs <;> positivity)).mpr ⟨hfib_sum, houter⟩

/-- Unconditional $n = 1$ lattice Eisenstein series summability for $\mathrm{Re}(s) > 1/2$. -/
theorem summable_latticeEisenstein_one {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    Summable (fun cd : ℤ × ℤ =>
      if cd = 0 then (0 : ℂ)
      else (((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-(s + 1 / 2))) := by
  refine (summable_latticeEisenstein_one_norm hs).of_norm_bounded (fun cd => ?_)
  split_ifs <;> simp

/-- Unconditional $n = 1$ upper half-plane Eisenstein series summability: for $z \in \mathbb{C}$
with $\mathrm{Im}(z) > 0$ and $\mathrm{Re}(s) > 1/2$,
$\sum_{(c, d) \in \mathbb{Z}^2 \setminus \{0\}} |c z + d|^{-(2s + 1)}$ converges absolutely. -/
theorem summable_upperHalfPlaneEisenstein_one {z s : ℂ} (hz : 0 < z.im)
    (hs : (1 : ℝ) / 2 < s.re) :
    Summable (fun cd : ℤ × ℤ =>
      if cd = 0 then (0 : ℂ)
      else ((‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ : ℝ) : ℂ) ^ (-(2 * s + 1))) := by
  let Cz : ℝ := (1 + 2 * z.re ^ 2) / z.im ^ 2 + 2
  have hCz_pos : 0 < Cz := by dsimp only [Cz]; positivity
  have hlat := (summable_latticeEisenstein_one_norm hs).mul_left (Cz ^ (s.re + 1 / 2))
  refine hlat.of_norm_bounded (fun cd => ?_)
  by_cases h0 : cd = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hnorm_sq : ‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2 =
        ((cd.1 : ℝ) * z.re + (cd.2 : ℝ)) ^ 2 + ((cd.1 : ℝ) * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    have hquad : (cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2 ≤ Cz * ‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2 := by
      rw [hnorm_sq]
      have hd : (cd.2 : ℝ) ^ 2 ≤
          2 * ((cd.1 : ℝ) * z.re + (cd.2 : ℝ)) ^ 2 + 2 * ((cd.1 : ℝ) * z.re) ^ 2 := by
        nlinarith [sq_nonneg ((cd.1 : ℝ) * z.re + (cd.2 : ℝ) + (cd.1 : ℝ) * z.re)]
      have hc : (1 + 2 * z.re ^ 2) * (cd.1 : ℝ) ^ 2 =
          ((1 + 2 * z.re ^ 2) / z.im ^ 2) * ((cd.1 : ℝ) * z.im) ^ 2 := by
        field_simp
      have hnonneg1 : 0 ≤ 2 * ((cd.1 : ℝ) * z.im) ^ 2 := by positivity
      have hnonneg2 : 0 ≤ ((1 + 2 * z.re ^ 2) / z.im ^ 2) *
          ((cd.1 : ℝ) * z.re + (cd.2 : ℝ)) ^ 2 := by positivity
      dsimp only [Cz]
      nlinarith
    have hcd_pos : 0 < (cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2 := by
      have hne : (cd.1 : ℝ) ≠ 0 ∨ (cd.2 : ℝ) ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Prod.ext (Int.cast_eq_zero.mp h.1) (Int.cast_eq_zero.mp h.2))
      rcases hne with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg (cd.2 : ℝ)]
      · linarith [sq_pos_of_ne_zero h2, sq_nonneg (cd.1 : ℝ)]
    have hcz_pos : 0 < ‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ := by
      have hsq_pos : 0 < ‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2 := by nlinarith
      exact norm_pos_iff.mpr (by intro h; simp [h] at hsq_pos)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hcz_pos, Complex.norm_cpow_eq_rpow_re_of_pos hcd_pos]
    have hre1 : (-(2 * s + 1)).re = -(2 * (s.re + 1 / 2)) := by
      simp [Complex.add_re, Complex.mul_re]; ring
    have hre2 : (-(s + 1 / 2)).re = -(s.re + 1 / 2) := by
      simp [Complex.add_re]
    rw [hre1, hre2, Real.rpow_neg hcz_pos.le, Real.rpow_neg hcd_pos.le]
    have hpow_cz : ‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ (2 * (s.re + 1 / 2)) =
        (‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2) ^ (s.re + 1 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcz_pos.le]
      congr 1
    rw [hpow_cz]
    have hpow_le : ((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2) ^ (s.re + 1 / 2) ≤
        Cz ^ (s.re + 1 / 2) * (‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2) ^ (s.re + 1 / 2) := by
      rw [← Real.mul_rpow hCz_pos.le (sq_nonneg _)]
      exact Real.rpow_le_rpow hcd_pos.le hquad (by linarith)
    have h1 : (‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2) ^ (s.re + 1 / 2) > 0 := by positivity
    have h2 : ((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2) ^ (s.re + 1 / 2) > 0 := by positivity
    have h3 : Cz ^ (s.re + 1 / 2) > 0 := by positivity
    rw [inv_le_comm₀ h1 (mul_pos h3 (inv_pos.mpr h2))]
    calc (Cz ^ (s.re + 1 / 2) * (((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2) ^ (s.re + 1 / 2))⁻¹)⁻¹
        = (Cz ^ (s.re + 1 / 2))⁻¹ * ((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2) ^ (s.re + 1 / 2) := by
          rw [mul_inv, inv_inv]
      _ ≤ (Cz ^ (s.re + 1 / 2))⁻¹ *
            (Cz ^ (s.re + 1 / 2) * (‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2) ^ (s.re + 1 / 2)) := by
          gcongr
      _ = (‖(cd.1 : ℂ) * z + (cd.2 : ℂ)‖ ^ 2) ^ (s.re + 1 / 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul]

end WeilConvergence

/-! ### Section 2: Fourier Expansion, Hermitian Rank Strata, and Whittaker Factorization -/

section HermitianRankStrata

variable (n r : ℕ) (E : Type*) [Field E] [StarRing E]

/-- The stratum of $n \times n$ Hermitian matrices over $E$ of exact matrix rank $r$. -/
def hermitianRankStratum : Set (HermitianMat n E) :=
  { β | β.1.rank = r }

variable {n r E}

@[simp, grind =] theorem mem_hermitianRankStratum_iff {β : HermitianMat n E} :
    β ∈ hermitianRankStratum n r E ↔ β.1.rank = r := by rfl

/-- The strata of ranks $0, 1, \dots, n$ cover all $n \times n$ Hermitian matrices. -/
theorem hermitianRankStratum_iUnion :
    (⋃ r : Fin (n + 1), hermitianRankStratum n r.val E) = Set.univ := by
  ext β
  simp only [Set.mem_iUnion, mem_hermitianRankStratum_iff, Set.mem_univ, iff_true]
  have hle : β.1.rank ≤ n := by simpa using Matrix.rank_le_height β.1
  exact ⟨⟨β.1.rank, Nat.lt_succ_of_le hle⟩, rfl⟩

/-- Distinct rank strata of Hermitian matrices are pairwise disjoint. -/
theorem hermitianRankStratum_pairwiseDisjoint :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (n + 1)))
      (fun r => hermitianRankStratum n r.val E) := by
  intro r₁ _ r₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro β h₁ h₂
  exact hne (Fin.ext ((mem_hermitianRankStratum_iff.mp h₁).symm.trans
    (mem_hermitianRankStratum_iff.mp h₂)))

/-- Congruence by $\mathrm{GL}_n(E)$ preserves the rank of a Hermitian matrix. -/
theorem hermCongruence_rank (a : GL (Fin n) E) (β : HermitianMat n E) :
    (hermCongruence a.val β).1.rank = β.1.rank := by
  rw [hermCongruence_coe]
  have ha : IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det _).mp ⟨a, rfl⟩
  have haH : IsUnit (a.valᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨(glConjTransposeInv n E a)⁻¹,
      glConjTransposeInv_inv_coe n E a⟩
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ haH,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ha]

/-- Congruence by $\mathrm{GL}_n(E)$ preserves every Hermitian rank stratum. -/
theorem hermCongruence_mem_hermitianRankStratum (a : GL (Fin n) E)
    (β : HermitianMat n E) :
    hermCongruence a.val β ∈ hermitianRankStratum n r E ↔ β ∈ hermitianRankStratum n r E := by
  rw [mem_hermitianRankStratum_iff, mem_hermitianRankStratum_iff, hermCongruence_rank]

end HermitianRankStrata

section FourierAndWhittaker

/-- The Siegel Fourier coefficient of $\Phi : G \to \mathbb{C}$ against character $\psi$ on $N$:
$W_\psi(\Phi, g) = \int_N \Phi(\mathrm{lift}(u)\, g)\, \overline{\psi(u)}\, d\mu(u)$. -/
noncomputable def siegelFourierCoeff {N G : Type*} [MeasurableSpace N] [Mul G]
    (μ : Measure N) (lift : N → G) (ψ : N → ℂ) (Φ : G → ℂ) (g : G) : ℂ :=
  ∫ u, Φ (lift u * g) * star (ψ u) ∂μ

theorem siegelFourierCoeff_def {N G : Type*} [MeasurableSpace N] [Mul G]
    (μ : Measure N) (lift : N → G) (ψ : N → ℂ) (Φ : G → ℂ) (g : G) :
    siegelFourierCoeff μ lift ψ Φ g = ∫ u, Φ (lift u * g) * star (ψ u) ∂μ := by rfl

/-- Character-orthogonality vanishing on lower Bruhat cells: if $\Phi$ is left-invariant under a
subgroup $H \le N$ on which the character $\psi : N \to \mathbb{C}^\times$ is nontrivial, then
the Siegel Fourier coefficient $W_\psi(\Phi, g)$ vanishes identically. -/
theorem siegelFourierCoeff_eq_zero_of_nontrivial_char {N G : Type*} [Group N] [MeasurableSpace N]
    [MeasurableMul N] [Group G] (μ : Measure N) [μ.IsMulLeftInvariant]
    (lift : N →* G) (ψ : N →* ℂ) (H : Subgroup N) (Φ : G → ℂ) (g : G)
    (hΦ : ∀ (h : H) (u : N), Φ (lift ((h : N) * u) * g) = Φ (lift u * g))
    (hψ : ∃ h : H, ψ h ≠ 1) :
    siegelFourierCoeff μ lift ψ Φ g = 0 := by
  rcases hψ with ⟨h, hh⟩
  have hshift : siegelFourierCoeff μ lift ψ Φ g =
      star (ψ h) * siegelFourierCoeff μ lift ψ Φ g := by
    rw [siegelFourierCoeff_def, ← integral_const_mul]
    rw [← MeasureTheory.integral_mul_left_eq_self (μ := μ)
      (fun u => Φ (lift u * g) * star (ψ u)) (h : N)]
    congr 1; funext u
    rw [hΦ h u, map_mul, star_mul]
    ring
  have hmul : (1 - star (ψ h)) * siegelFourierCoeff μ lift ψ Φ g = 0 := by
    linear_combination hshift
  have hne : (1 : ℂ) - star (ψ h) ≠ 0 := by
    intro h0
    have hst : star (ψ h) = 1 := (sub_eq_zero.mp h0).symm
    have h1 := congrArg star hst
    simp only [star_star, star_one] at h1
    exact hh h1
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Binary global-to-local Whittaker integral factorization on a product measure space. -/
theorem whittakerIntegral_prod_factorization {N₁ N₂ : Type*}
    [MeasurableSpace N₁] [MeasurableSpace N₂]
    (μ₁ : Measure N₁) (μ₂ : Measure N₂) [SFinite μ₁] [SFinite μ₂]
    (f₁ : N₁ → ℂ) (f₂ : N₂ → ℂ) (ψ₁ : N₁ → ℂ) (ψ₂ : N₂ → ℂ) :
    (∫ u : N₁ × N₂, (f₁ u.1 * f₂ u.2) * star (ψ₁ u.1 * ψ₂ u.2) ∂(μ₁.prod μ₂)) =
      (∫ u₁, f₁ u₁ * star (ψ₁ u₁) ∂μ₁) * (∫ u₂, f₂ u₂ * star (ψ₂ u₂) ∂μ₂) := by
  have hrew : (fun u : N₁ × N₂ => (f₁ u.1 * f₂ u.2) * star (ψ₁ u.1 * ψ₂ u.2)) =
      (fun u : N₁ × N₂ => (f₁ u.1 * star (ψ₁ u.1)) * (f₂ u.2 * star (ψ₂ u.2))) := by
    funext u; rw [star_mul]; ring
  rw [hrew]
  exact MeasureTheory.integral_prod_mul (fun u₁ => f₁ u₁ * star (ψ₁ u₁))
    (fun u₂ => f₂ u₂ * star (ψ₂ u₂))

/-- Finite-place global-to-local Whittaker integral factorization over any finite set of
places. -/
theorem whittakerIntegral_pi_factorization {ι : Type*} [Fintype ι]
    {N : ι → Type*} [∀ i, MeasurableSpace (N i)]
    (μ : ∀ i, Measure (N i)) [∀ i, SigmaFinite (μ i)]
    (f ψ : ∀ i, N i → ℂ) :
    (∫ u : ∀ i, N i, (∏ i, f i (u i)) * star (∏ i, ψ i (u i)) ∂(Measure.pi μ)) =
      ∏ i, ∫ uᵢ, f i uᵢ * star (ψ i uᵢ) ∂(μ i) := by
  have hrew : (fun u : ∀ i, N i => (∏ i, f i (u i)) * star (∏ i, ψ i (u i))) =
      (fun u : ∀ i, N i => ∏ i, (f i (u i) * star (ψ i (u i)))) := by
    funext u
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hrew]
  exact MeasureTheory.integral_fintype_prod_eq_prod (fun i uᵢ => f i uᵢ * star (ψ i uᵢ))

end FourierAndWhittaker

/-! ### Section 3: Unramified Siegel Polynomials, `n = 1` Evaluation, and Intertwining Operator -/

section UnramifiedSiegelPoly

/-- Local normalizing factor
$b_n(s, \chi) = \prod_{k=0}^{n-1} (1 - \chi \varepsilon^k q^{-(2s + n - k)})^{-1}$
for the unramified degenerate principal series on $\mathrm{U}(n, n)$. -/
noncomputable def siegelNormalizingFactor (n : ℕ) (q χVal εVal s : ℂ) : ℂ :=
  (∏ k ∈ Finset.range n, (1 - χVal * εVal ^ k * q ^ (-(2 * s + (n : ℂ) - (k : ℂ)))))⁻¹

theorem siegelNormalizingFactor_def (n : ℕ) (q χVal εVal s : ℂ) :
    siegelNormalizingFactor n q χVal εVal s =
      (∏ k ∈ Finset.range n,
        (1 - χVal * εVal ^ k * q ^ (-(2 * s + (n : ℂ) - (k : ℂ)))))⁻¹ := by rfl

@[simp] theorem siegelNormalizingFactor_zero (q χVal εVal s : ℂ) :
    siegelNormalizingFactor 0 q χVal εVal s = 1 := by
  simp [siegelNormalizingFactor_def]

@[simp] theorem siegelNormalizingFactor_one (q χVal εVal s : ℂ) :
    siegelNormalizingFactor 1 q χVal εVal s = (1 - χVal * q ^ (-(2 * s + 1)))⁻¹ := by
  simp [siegelNormalizingFactor_def]

/-- The unramified rank-1 Siegel polynomial $F_d(X) = \sum_{k=0}^d X^k$. -/
def siegelPolyOne (d : ℕ) (X : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), X ^ k

theorem siegelPolyOne_def (d : ℕ) (X : ℂ) :
    siegelPolyOne d X = ∑ k ∈ Finset.range (d + 1), X ^ k := by rfl

@[simp] theorem siegelPolyOne_zero (X : ℂ) : siegelPolyOne 0 X = 1 := by
  simp [siegelPolyOne_def]

theorem siegelPolyOne_succ (d : ℕ) (X : ℂ) :
    siegelPolyOne (d + 1) X = siegelPolyOne d X + X ^ (d + 1) := by
  simp [siegelPolyOne_def, Finset.sum_range_succ]

theorem siegelPolyOne_mul_sub_one (d : ℕ) (X : ℂ) :
    (1 - X) * siegelPolyOne d X = 1 - X ^ (d + 1) := by
  induction d with
  | zero => simp [siegelPolyOne_zero]
  | succ d ih =>
    rw [siegelPolyOne_succ, mul_add, ih]
    ring

theorem siegelPolyOne_eq_div (d : ℕ) {X : ℂ} (hX : X ≠ 1) :
    siegelPolyOne d X = (1 - X ^ (d + 1)) / (1 - X) := by
  have h1 : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
  exact eq_div_of_mul_eq h1 (by rw [mul_comm]; exact siegelPolyOne_mul_sub_one d X)

/-- Unramified $n = 1$ shell-by-shell local Whittaker sum evaluation: summing the shell
contributions for $v(b) \ge 0$, $v(b) = -m$ ($1 \le m \le d$), and $v(b) = -(d+1)$ yields
$(1 - q^{-1} X)\, F_d(X)$ with $X = \chi q^{-2s}$. -/
theorem whittakerOne_shellSum_eq_siegelPoly (d : ℕ) (q χVal εVal s : ℂ) (hq : q ≠ 0) :
    let X : ℂ := χVal * q ^ (-(2 * s))
    1 + (∑ m ∈ Finset.Icc 1 d, (1 - q⁻¹) * X ^ m) - q⁻¹ * X ^ (d + 1) =
      (siegelNormalizingFactor 1 q χVal εVal s)⁻¹ * siegelPolyOne d X := by
  intro X
  have hcpow : q ^ (-(2 * s + 1)) = q⁻¹ * q ^ (-(2 * s)) := by
    have h1 : -(2 * s + 1) = (-1 : ℂ) + (-(2 * s)) := by ring
    rw [h1, Complex.cpow_add _ _ hq, Complex.cpow_neg_one]
  have hnorm : (siegelNormalizingFactor 1 q χVal εVal s)⁻¹ = 1 - q⁻¹ * X := by
    rw [siegelNormalizingFactor_one, inv_inv, hcpow]
    dsimp only [X]; ring
  rw [hnorm]
  induction d with
  | zero =>
    simp [siegelPolyOne_zero]
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : d + 1 ∉ Finset.Icc 1 d := by simp
    rw [hIcc, Finset.sum_insert hnotmem, siegelPolyOne_succ]
    linear_combination ih

/-- Closed-form unramified $n = 1$ Whittaker evaluation in terms of the normalizing factor
$b_1(s, \chi)^{-1}$ and the Siegel polynomial $F_d(\chi q^{-2s})$. -/
theorem whittakerOne_unramified_eq_siegelPoly (d : ℕ) (q χVal εVal s : ℂ) :
    (1 - χVal * q ^ (-(2 * s + 1))) * siegelPolyOne d (χVal * q ^ (-(2 * s))) =
      (siegelNormalizingFactor 1 q χVal εVal s)⁻¹ *
        siegelPolyOne d (χVal * q ^ (-(2 * s))) := by
  rw [siegelNormalizingFactor_one, inv_inv]

/-- Unit-valuation ($d = 0$) Casselman–Shalika normalization for $n = 1$: the Siegel polynomial
evaluates to $1$. -/
theorem whittakerOne_unramified_unit (q χVal εVal s : ℂ) :
    (siegelNormalizingFactor 1 q χVal εVal s)⁻¹ * siegelPolyOne 0 (χVal * q ^ (-(2 * s))) =
      1 - χVal * q ^ (-(2 * s + 1)) := by
  simp

end UnramifiedSiegelPoly

section IntertwiningAndConstantTerm

/-- The Siegel intertwining operator $M(s) f(g) = \int_N f(w\, u(b)\, g)\, d\mu(b)$. -/
noncomputable def siegelIntertwiningOp {N G : Type*} [MeasurableSpace N] [Mul G]
    (μ : Measure N) (w : G) (u : N → G) (f : G → ℂ) (g : G) : ℂ :=
  ∫ b : N, f (w * u b * g) ∂μ

theorem siegelIntertwiningOp_def {N G : Type*} [MeasurableSpace N] [Mul G]
    (μ : Measure N) (w : G) (u : N → G) (f : G → ℂ) (g : G) :
    siegelIntertwiningOp μ w u f g = ∫ b : N, f (w * u b * g) ∂μ := by rfl

/-- Formal equivariance of the intertwining operator $M(s)$: under conjugation
$w u(b) p = p' w u(\varphi(b))$ with $|\nu(p')| = |\nu(p)|^{-1}$ and Jacobian
$\varphi_* \mu = |\nu(p)|^n \mu$, the Siegel parabolic exponent shifts from $s + n/2$ to
$-s + n/2$. -/
theorem siegelIntertwiningOp_left_mul {N G : Type*} [Group G] [MeasurableSpace N]
    (P : Subgroup G) (χ : P →* ℂˣ) (ν : P →* ℝˣ) (n : ℕ) (s : ℂ)
    (μ : Measure N) (w : G) (u : N → G)
    {f : G → ℂ} (hf : f ∈ SiegelSection G P χ ν n s)
    (p p' : P) (φ : N → N) (hφ : MeasurableEmbedding φ)
    (hconj : ∀ b : N, w * u b * (p : G) = (p' : G) * (w * u (φ b)))
    (hν' : |(ν p' : ℝ)| = |(ν p : ℝ)|⁻¹)
    (hjac : Measure.map φ μ = ENNReal.ofReal (|(ν p : ℝ)| ^ n) • μ)
    (g : G) :
    siegelIntertwiningOp μ w u f ((p : G) * g) =
      (χ p' : ℂ) * (((|(ν p : ℝ)| : ℝ) : ℂ) ^ (-s + (n : ℂ) / 2)) *
        siegelIntertwiningOp μ w u f g := by
  have hν_pos : (0 : ℝ) < |(ν p : ℝ)| := abs_pos.mpr (Units.ne_zero (ν p))
  have h1 : ∀ b : N, f (w * u b * ((p : G) * g)) =
      siegelFactor P χ ν n s p' * f (w * u (φ b) * g) := by
    intro b
    rw [← mul_assoc (w * u b) (p : G) g, hconj b, mul_assoc (p' : G) (w * u (φ b)) g,
      (mem_siegelSection_iff G P χ ν n s).mp hf p' (w * u (φ b) * g)]
  rw [siegelIntertwiningOp_def, siegelIntertwiningOp_def]
  simp_rw [h1]
  rw [integral_const_mul]
  have hmap : (∫ b : N, f (w * u (φ b) * g) ∂μ) =
      ((|(ν p : ℝ)| ^ n : ℝ) : ℂ) * ∫ b : N, f (w * u b * g) ∂μ := by
    rw [← hφ.integral_map (fun b => f (w * u b * g)), hjac, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  rw [hmap, ← mul_assoc]
  congr 1
  rw [siegelFactor_def, hν', Complex.ofReal_inv, Complex.ofReal_pow, mul_assoc]
  congr 1
  have hinv_cpow : (((|(ν p : ℝ)| : ℝ) : ℂ)⁻¹) ^ (s + (n : ℂ) / 2) =
      (((|(ν p : ℝ)| : ℝ) : ℂ)) ^ (-(s + (n : ℂ) / 2)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_mul]
    · simp
    · simp only [Complex.mul_im, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
        zero_mul, mul_zero, add_zero, Complex.log_im,
        Complex.arg_ofReal_of_nonneg hν_pos.le, neg_zero]
      linarith [Real.pi_pos]
    · simp only [Complex.mul_im, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
        zero_mul, mul_zero, add_zero, Complex.log_im,
        Complex.arg_ofReal_of_nonneg hν_pos.le, neg_zero]
      exact Real.pi_pos.le
  have hnat_cpow : (((|(ν p : ℝ)| : ℝ) : ℂ)) ^ n = (((|(ν p : ℝ)| : ℝ) : ℂ)) ^ (n : ℂ) :=
    (Complex.cpow_natCast _ n).symm
  rw [hinv_cpow, hnat_cpow, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hν_pos.ne')]
  congr 1; ring

/-- The $n = 1$ constant term identity $E_0(g) = f(g) + M(s) f(g)$ deduced from the
$r = 0, 1$ Bruhat cell decomposition: integrating the trivial cell ($r = 0$) over the compact
unipotent quotient yields $f(g)$, while unfolding the open cell ($r = 1$) yields $M(s) f(g)$. -/
theorem constantTermOne_eq_add_intertwining
    {G N_quot N : Type*} [Group G] [MeasurableSpace N_quot] [MeasurableSpace N]
    {Γ : Subgroup G} (P_Γ : Subgroup Γ)
    (rk : Γ → Fin 2) (hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ)
    (μ_q : Measure N_quot) [IsProbabilityMeasure μ_q] (lift_q : N_quot → G)
    (μ_N : Measure N) (w₁ : G) (u_N : N → G)
    (f : G → ℂ) (hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g)
    (g : G)
    (hsum : ∀ x : N_quot, Summable (eisensteinCosetTerm P_Γ f hf (lift_q x * g)))
    (hint₀ : Integrable (fun x : N_quot =>
      siegelEisensteinBruhatCell P_Γ rk hrk f hf 0 (lift_q x * g)) μ_q)
    (hint₁ : Integrable (fun x : N_quot =>
      siegelEisensteinBruhatCell P_Γ rk hrk f hf 1 (lift_q x * g)) μ_q)
    (hcell₀ : ∀ x : N_quot,
      siegelEisensteinBruhatCell P_Γ rk hrk f hf 0 (lift_q x * g) = f g)
    (hcell₁ : (∫ x : N_quot,
      siegelEisensteinBruhatCell P_Γ rk hrk f hf 1 (lift_q x * g) ∂μ_q) =
      siegelIntertwiningOp μ_N w₁ u_N f g) :
    siegelFourierCoeff μ_q lift_q (fun _ => 1) (siegelEisensteinSeries P_Γ f hf) g =
      f g + siegelIntertwiningOp μ_N w₁ u_N f g := by
  rw [siegelFourierCoeff_def]
  have hrew : (fun x : N_quot =>
      siegelEisensteinSeries P_Γ f hf (lift_q x * g) * star (1 : ℂ)) =
      (fun x : N_quot =>
        siegelEisensteinBruhatCell P_Γ rk hrk f hf 0 (lift_q x * g) +
        siegelEisensteinBruhatCell P_Γ rk hrk f hf 1 (lift_q x * g)) := by
    funext x
    rw [star_one, mul_one,
      siegelEisensteinSeries_eq_sum_bruhatCells P_Γ rk hrk f hf (lift_q x * g) (hsum x),
      Fin.sum_univ_two]
  rw [hrew, integral_add hint₀ hint₁, hcell₁]
  simp_rw [hcell₀]
  rw [integral_const, probReal_univ, one_smul]

end IntertwiningAndConstantTerm

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness: unconditional convergence at $s = 1$ ($\mathrm{Re}(1) = 1 > 1/2$) for both
the lattice Eisenstein sum and the upper half-plane sum at $z = i$. -/
private theorem witness_convergence_s_eq_one :
    Summable (fun cd : ℤ × ℤ =>
      if cd = 0 then (0 : ℂ)
      else (((cd.1 : ℝ) ^ 2 + (cd.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((1 : ℂ) + 1 / 2))) ∧
    Summable (fun cd : ℤ × ℤ =>
      if cd = 0 then (0 : ℂ)
      else ((‖(cd.1 : ℂ) * Complex.I + (cd.2 : ℂ)‖ : ℝ) : ℂ) ^ (-(2 * (1 : ℂ) + 1))) :=
  ⟨summable_latticeEisenstein_one (by norm_num),
   summable_upperHalfPlaneEisenstein_one (by norm_num) (by norm_num)⟩

/-- Concrete witness: the $n = 1$ unramified Siegel polynomial evaluates to $1$ at $d = 0$ and
$1 + X$ at $d = 1$. -/
private theorem witness_siegelPolyOne (X : ℂ) :
    siegelPolyOne 0 X = 1 ∧ siegelPolyOne 1 X = 1 + X := by
  refine ⟨siegelPolyOne_zero X, ?_⟩
  rw [siegelPolyOne_succ, siegelPolyOne_zero, pow_one]

/-- Concrete witness: an instantiated two-coset constant-term identity on $S_2$ with nontrivial
rank-$0$ and rank-$1$ cells, together with an explicit unramified $n = 1$ shell-sum evaluation at
$d = 1, q = 2, \chi = 1, s = 1$. -/
private theorem witness_constantTermOne_and_whittaker :
    (let G := Equiv.Perm (Fin 2)
     let P_Γ : Subgroup (⊤ : Subgroup G) := ⊥
     let f : G → ℂ := fun x => if x = 1 then 1 else 2
     let hf : ∀ (p : P_Γ) (g : G), f (((p : (⊤ : Subgroup G)) : G) * g) = f g := fun p _ => by
       have hp : (p : (⊤ : Subgroup G)) = 1 := Subgroup.mem_bot.mp p.2; simp [hp]
     let μ : Measure (Fin 2) := Measure.dirac 0
     siegelFourierCoeff μ (fun _ => (1 : G)) (fun _ => 1)
         (siegelEisensteinSeries P_Γ f hf) 1 =
       f 1 + siegelIntertwiningOp μ (Equiv.swap (0 : Fin 2) 1) (fun _ => 1) f 1) ∧
    (1 + (∑ m ∈ Finset.Icc 1 1, (1 - (2 : ℂ)⁻¹) * ((1 : ℂ) * (2 : ℂ) ^ (-(2 * (1 : ℂ)))) ^ m) -
        (2 : ℂ)⁻¹ * ((1 : ℂ) * (2 : ℂ) ^ (-(2 * (1 : ℂ)))) ^ 2 =
      (siegelNormalizingFactor 1 2 1 1 1)⁻¹ *
        siegelPolyOne 1 ((1 : ℂ) * (2 : ℂ) ^ (-(2 * (1 : ℂ))))) := by
  refine ⟨?_, whittakerOne_shellSum_eq_siegelPoly 1 2 1 1 1 (by norm_num)⟩
  dsimp only
  let G := Equiv.Perm (Fin 2)
  let Γ : Subgroup G := ⊤
  let P_Γ : Subgroup Γ := ⊥
  let rk : Γ → Fin 2 := fun γ => if (γ : G) = 1 then 0 else 1
  have hrk : ∀ (p : P_Γ) (γ : Γ), rk ((p : Γ) * γ) = rk γ := fun p _ => by
    have hp : (p : Γ) = 1 := Subgroup.mem_bot.mp p.2; simp [hp]
  let f : G → ℂ := fun x => if x = 1 then 1 else 2
  have hf : ∀ (p : P_Γ) (g : G), f (((p : Γ) : G) * g) = f g := fun p _ => by
    have hp : (p : Γ) = 1 := Subgroup.mem_bot.mp p.2; simp [hp]
  let μ : Measure (Fin 2) := Measure.dirac 0
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1 : G) ≠ 1 := by decide
  have hcell₀_pt : siegelEisensteinBruhatCell P_Γ rk hrk f hf 0 (1 * 1) = f 1 := by
    rw [siegelEisensteinBruhatCell_def]
    let c₀ : { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = 0 } :=
      ⟨Quotient.mk (leftCosetSetoid P_Γ) 1, by simp [rk]⟩
    have huniq : ∀ c : { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = 0 }, c = c₀ := by
      rintro ⟨c, hc⟩
      refine Subtype.ext (Quotient.inductionOn c (fun γ hγ => ?_) hc)
      have h1 : γ = 1 := by
        by_contra hne
        have hval : (γ : G) ≠ 1 := fun h => hne (Subtype.ext h)
        have hrk1 : rk γ = 1 := by
          dsimp only [rk]; exact ite_eq_right_iff.mpr (fun h => absurd h hval)
        rw [cosetRank_mk, hrk1] at hγ; exact absurd hγ (by decide)
      subst h1; rfl
    rw [tsum_eq_single c₀ (fun c hc => absurd (huniq c) hc)]; simp [c₀, f]
  have hcell₁_pt : siegelEisensteinBruhatCell P_Γ rk hrk f hf 1 (1 * 1) = 2 := by
    rw [siegelEisensteinBruhatCell_def]
    let γ₁ : Γ := ⟨Equiv.swap 0 1, trivial⟩
    have hγ₁_rk : rk γ₁ = 1 := by
      dsimp only [rk, γ₁]; exact ite_eq_right_iff.mpr (fun h => absurd h hswap_ne)
    let c₁ : { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = 1 } :=
      ⟨Quotient.mk (leftCosetSetoid P_Γ) γ₁, by rw [cosetRank_mk, hγ₁_rk]⟩
    have huniq : ∀ c : { c : ParabolicCoset P_Γ // cosetRank P_Γ rk hrk c = 1 }, c = c₁ := by
      rintro ⟨c, hc⟩
      refine Subtype.ext (Quotient.inductionOn c (fun γ hγ => ?_) hc)
      have hne : (γ : G) ≠ 1 := fun h1 => by
        have hrk0 : rk γ = 0 := by
          dsimp only [rk]; exact ite_eq_left_iff.mpr (fun h => absurd h1 h)
        rw [cosetRank_mk, hrk0] at hγ; exact absurd hγ (by decide)
      have hγ1 : γ = γ₁ := Subtype.ext
        (((by decide : ∀ σ : G, σ = 1 ∨ σ = Equiv.swap 0 1) γ.1).resolve_left hne)
      subst hγ1; rfl
    rw [tsum_eq_single c₁ (fun c hc => absurd (huniq c) hc)]; simp [c₁, f, γ₁, hswap_ne]
  have hcell₁ : (∫ _ : Fin 2, siegelEisensteinBruhatCell P_Γ rk hrk f hf 1 (1 * 1) ∂μ) =
      siegelIntertwiningOp μ (Equiv.swap (0 : Fin 2) 1) (fun _ => 1) f 1 := by
    rw [siegelIntertwiningOp_def]
    simp only [hcell₁_pt, integral_const, probReal_univ, one_smul]
    simp [f, hswap_ne]
  exact constantTermOne_eq_add_intertwining P_Γ rk hrk μ (fun _ => 1) μ
    (Equiv.swap 0 1) (fun _ => 1) f hf 1 (fun _ => Summable.of_finite)
    (by simp only [hcell₀_pt]; exact integrable_const _)
    (by simp only [hcell₁_pt]; exact integrable_const _) (fun _ => hcell₀_pt) hcell₁

end ConcreteWitnesses

end PaperLib.UnitarySiegelEisenstein
