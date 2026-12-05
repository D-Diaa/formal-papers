module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.BlockSucc
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

/-!
# Non-Archimedean $\mathrm{GL}_n(K)$ Iwasawa Decomposition, Coweights, and Spherical Vectors

Concrete non-Archimedean linear-algebraic and principal-series foundations for
$\mathrm{GL}_n(K) = \mathrm{GL}(\mathrm{Fin}\,n, K)$ over valuative and non-Archimedean local
fields $K$:

1. **Concrete Matrix Subgroups and Levi Factorization**:
   - the maximal compact integral subgroup `Automorphic.PadicIwasawa.integralGL`
     ($K_0 = \mathrm{GL}_n(\mathcal{O}_K) \le \mathrm{GL}_n(K)$), characterized both as the range
     of entrywise coercion from $\mathrm{GL}_n(\mathcal{O}_K)$ and by entrywise integrality of $g$
     and $g^{-1}$;
   - the standard upper-triangular Borel subgroup `Automorphic.PadicIwasawa.upperBorelGL` ($B(K)$),
     diagonal projection `Automorphic.PadicIwasawa.borelDiagUnit`, split diagonal torus
     homomorphism `Automorphic.PadicIwasawa.diagTorus`, uniformizer coweight cocharacter
     `Automorphic.PadicIwasawa.coweightDiag`, and upper unipotent radical
     `Automorphic.PadicIwasawa.upperUnipotentGL` ($N(K)$), together with the unique Levi
     factorization $B(R) = N(R) \cdot T(R)$ (`existsUnique_upperUnipotent_mul_diagTorus`).
2. **Unconditional Non-Archimedean Iwasawa Decomposition and Valuation Coweight**:
   - unconditional column-pivoting proof of $\mathrm{GL}_n(K) = B(K) \cdot K_0$
     for all $n \ge 0$ (`exists_mem_upperBorelGL_mul_mem_integralGL`);
   - characterization of $B(K) \cap \mathrm{GL}_n(\mathcal{O}_K) = B(\mathcal{O}_K)$, whose
     diagonal entries have unit valuation (`upperBorelGL_inf_integralGL_eq_map`,
     `valuation_borelDiagUnit_eq_one_of_mem_integralGL`);
   - well-definedness of the Borel diagonal valuations across Iwasawa factorizations
     (`normalizedValuation_borelDiagUnit_eq_of_mul_eq`) and the canonical left-$N(K)$-invariant,
     right-$K_0$-invariant valuation coweight `Automorphic.PadicIwasawa.iwasawaCoweight`, including
     the refined Cartan--Iwasawa factorization $g = u \cdot \varpi^{\lambda(g)} \cdot k$
     (`exists_mem_upperUnipotent_coweightDiag_mem_integralGL`) and mirabolic block compatibility
     (`iwasawaCoweight_glBlockSucc`).
3. **Borel Modular Character $\delta_B^{1/2}$, Unramified Spherical Vector, and Godement--Jacquet
   Bottom-Row Schwartz Indicator**:
   - the Weyl weight `Automorphic.PadicIwasawa.weylTwoRhoWeight`, Borel half-modulus
     `Automorphic.PadicIwasawa.borelHalfModulus`, and the mirabolic shift identity on
     `Fin.snoc μ 0` (`neg_sum_weylTwoRhoWeight_mul_snoc_zero`, `borelHalfModulus_snoc_zero`);
   - the unramified spherical principal-series vector `Automorphic.PadicIwasawa.sphericalVector`,
     its bi-invariance and torus evaluation (`sphericalVector_one`,
     `sphericalVector_mul_integralGL`, `sphericalVector_upperUnipotent_mul`,
     `sphericalVector_coweightDiag`), and mirabolic restriction (`sphericalVector_glBlockSucc`);
   - the Godement--Jacquet bottom-row Schwartz indicator
     `Automorphic.PadicIwasawa.bottomRowSchwartz` (with integrality predicate
     `Automorphic.PadicIwasawa.IsIntegralBottomRow`), its $(N(K), K_0)$-invariance, and exact
     nonnegativity / polynomial-dominant-weight characterization (`0 ≤ μ (Fin.last n)` and
     `λ.IsPolynomial`).
4. **Concrete $\mathbb{Q}_p$ Witnesses and Sharpness Counterexamples**:
   - explicit instantiation over $\mathbb{Q}_p$ (`padicUniformizer`, `padicLowerUnipotentTwo`) in
     ranks $2$ and $3$, proving that `padicLowerUnipotentTwo p` ($\begin{psmallmatrix} 1 & 0 \\
     p^{-1} & 1 \end{psmallmatrix}$) has Iwasawa coweight $(1, -1) \ne (0, 0)$ (so Iwasawa
     coweights differ from diagonal entry valuations outside $B(\mathbb{Q}_p)$) and annihilates
     `bottomRowSchwartz`.

## Main declarations

- `Automorphic.PadicIwasawa.integralGL`, `Automorphic.PadicIwasawa.upperBorelGL`,
  `Automorphic.PadicIwasawa.diagTorus`, `Automorphic.PadicIwasawa.coweightDiag`,
  `Automorphic.PadicIwasawa.borelDiagUnit`, `Automorphic.PadicIwasawa.upperUnipotentGL`
- `Automorphic.PadicIwasawa.existsUnique_upperUnipotent_mul_diagTorus`,
  `Automorphic.PadicIwasawa.exists_mem_upperBorelGL_mul_mem_integralGL`,
  `Automorphic.PadicIwasawa.upperBorelGL_inf_integralGL_eq_map`,
  `Automorphic.PadicIwasawa.normalizedValuation_borelDiagUnit_eq_of_mul_eq`
- `Automorphic.PadicIwasawa.iwasawaCoweight`,
  `Automorphic.PadicIwasawa.exists_mem_upperUnipotent_coweightDiag_mem_integralGL`,
  `Automorphic.PadicIwasawa.iwasawaCoweight_glBlockSucc`
- `Automorphic.PadicIwasawa.weylTwoRhoWeight`, `Automorphic.PadicIwasawa.borelHalfModulus`,
  `Automorphic.PadicIwasawa.neg_sum_weylTwoRhoWeight_mul_snoc_zero`,
  `Automorphic.PadicIwasawa.borelHalfModulus_snoc_zero`
- `Automorphic.PadicIwasawa.sphericalVector`, `Automorphic.PadicIwasawa.IsIntegralBottomRow`,
  `Automorphic.PadicIwasawa.bottomRowSchwartz`,
  `Automorphic.PadicIwasawa.bottomRowSchwartz_dominantWeight_eq_one_iff`
- `Automorphic.PadicIwasawa.padicUniformizer`, `Automorphic.PadicIwasawa.padicLowerUnipotentTwo`,
  `Automorphic.PadicIwasawa.iwasawaCoweight_padicLowerUnipotentTwo`,
  `Automorphic.PadicIwasawa.bottomRowSchwartz_padicLowerUnipotentTwo`
-/

@[expose] public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped Pointwise

namespace Automorphic.PadicIwasawa

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### Concrete Subgroups of $\mathrm{GL}_n$ and Borel Levi Decomposition -/

section RingSubgroups

variable {R : Type*} [CommRing R] {n m : ℕ}

variable (R n) in
/-- The standard upper-triangular Borel subgroup $B_n(R) \le \mathrm{GL}_n(R)$ consisting of
invertible matrices whose entries vanish strictly below the main diagonal (`j < i`). -/
def upperBorelGL : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).IsUpperTriangular}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := by
    intro g h hg hh
    simpa only [Set.mem_ofPred_eq, Units.val_mul] using hg.mul hh
  inv_mem' := by
    intro g hg
    simpa only [Set.mem_ofPred_eq, Matrix.coe_units_inv] using
      Matrix.blockTriangular_inv_of_blockTriangular hg

/-- Membership in `upperBorelGL R n` is vanishing strictly below the diagonal. -/
@[scoped simp] theorem mem_upperBorelGL_iff {g : GL (Fin n) R} :
    g ∈ upperBorelGL R n ↔ ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) R) i j = 0 :=
  ⟨fun h _ _ hji ↦ h hji, fun h _ _ hji ↦ h _ _ hji⟩

/-- Matrix-level `IsUpperTriangular` characterization of `upperBorelGL R n`. -/
theorem mem_upperBorelGL_iff_isUpperTriangular {g : GL (Fin n) R} :
    g ∈ upperBorelGL R n ↔ (g : Matrix (Fin n) (Fin n) R).IsUpperTriangular := Iff.rfl

/-- The upper-left block embedding `glBlockSucc` carries `upperBorelGL R m` into
`upperBorelGL R (m + 1)`. -/
theorem glBlockSucc_mem_upperBorelGL {b : GL (Fin m) R} (hb : b ∈ upperBorelGL R m) :
    TauCeti.glBlockSucc R m b ∈ upperBorelGL R (m + 1) := by
  rw [mem_upperBorelGL_iff]
  intro i j hji
  rw [TauCeti.coe_glBlockSucc]
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hji.ne
    simp
  | cast i' =>
    obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (hji.trans (Fin.castSucc_lt_last i')).ne
    simp only [Matrix.blockSucc_castSucc_castSucc]
    exact hb (Fin.castSucc_lt_castSucc_iff.mp hji)

/-- Split diagonal torus homomorphism `(Fin n → Rˣ) →* GL (Fin n) R` sending `t` to the invertible
diagonal matrix with diagonal entries `t i`. -/
def diagTorus : (Fin n → Rˣ) →* GL (Fin n) R := TauCeti.diagGL

/-- Underlying matrix of `diagTorus t`. -/
@[scoped simp] theorem coe_diagTorus (t : Fin n → Rˣ) :
    (diagTorus t : Matrix (Fin n) (Fin n) R) = Matrix.diagonal (fun i ↦ (t i : R)) :=
  TauCeti.diagGL_coe t

/-- Matrix entries of `diagTorus t`. -/
@[scoped simp] theorem diagTorus_apply (t : Fin n → Rˣ) (i j : Fin n) :
    (diagTorus t : Matrix (Fin n) (Fin n) R) i j = if i = j then (t i : R) else 0 :=
  TauCeti.diagGL_apply t i j

/-- Determinant of `diagTorus t` as the product of its diagonal units. -/
@[scoped simp] theorem det_diagTorus (t : Fin n → Rˣ) : (diagTorus t).det = ∏ i : Fin n, t i :=
  TauCeti.det_diagGL t

/-- Every diagonal torus element belongs to `upperBorelGL R n`. -/
theorem diagTorus_mem_upperBorelGL (t : Fin n → Rˣ) : diagTorus t ∈ upperBorelGL R n := by
  rw [mem_upperBorelGL_iff]
  intro i j hji
  rw [diagTorus_apply, ite_eq_right hji.ne']

/-- Uniformizer coweight cocharacter sending `(ϖ, μ)` to `diag(ϖ^{μ_0}, …, ϖ^{μ_{n-1}})`. -/
def coweightDiag (ϖ : Rˣ) (μ : Fin n → ℤ) : GL (Fin n) R := diagTorus (fun i ↦ ϖ ^ (μ i))

/-- Definitional unfolding of `coweightDiag`. -/
theorem coweightDiag_def (ϖ : Rˣ) (μ : Fin n → ℤ) :
    coweightDiag ϖ μ = diagTorus (fun i ↦ ϖ ^ (μ i)) := rfl

/-- Matrix entries of `coweightDiag ϖ μ`. -/
@[scoped simp] theorem coweightDiag_apply (ϖ : Rˣ) (μ : Fin n → ℤ) (i j : Fin n) :
    (coweightDiag ϖ μ : Matrix (Fin n) (Fin n) R) i j =
      if i = j then ((ϖ ^ (μ i) : Rˣ) : R) else 0 := by
  rw [coweightDiag_def, diagTorus_apply]

/-- The zero coweight evaluates to the identity matrix in `GL (Fin n) R`. -/
@[simp] theorem coweightDiag_zero (ϖ : Rˣ) : coweightDiag ϖ (0 : Fin n → ℤ) = 1 := by
  rw [coweightDiag_def]
  have h1 : (fun i : Fin n ↦ ϖ ^ ((0 : Fin n → ℤ) i)) = 1 := funext fun i ↦ by simp
  rw [h1, map_one]

/-- Addition of coweights corresponds to multiplication of `coweightDiag` torus elements. -/
theorem coweightDiag_add (ϖ : Rˣ) (μ ν : Fin n → ℤ) :
    coweightDiag ϖ (μ + ν) = coweightDiag ϖ μ * coweightDiag ϖ ν := by
  rw [coweightDiag_def, coweightDiag_def, coweightDiag_def, ← map_mul]
  exact congrArg diagTorus (funext fun i ↦ _root_.zpow_add ϖ (μ i) (ν i))

/-- Negation of coweights corresponds to inversion of `coweightDiag` torus elements. -/
theorem coweightDiag_neg (ϖ : Rˣ) (μ : Fin n → ℤ) :
    coweightDiag ϖ (-μ) = (coweightDiag ϖ μ)⁻¹ := by
  rw [coweightDiag_def, coweightDiag_def, ← map_inv]
  exact congrArg diagTorus (funext fun i ↦ zpow_neg ϖ (μ i))

/-- Every `coweightDiag` element lies in `upperBorelGL R n`. -/
theorem coweightDiag_mem_upperBorelGL (ϖ : Rˣ) (μ : Fin n → ℤ) :
    coweightDiag ϖ μ ∈ upperBorelGL R n := diagTorus_mem_upperBorelGL _

/-- Determinant of `coweightDiag ϖ μ` equals `ϖ ^ (∑ i, μ i)`. -/
@[scoped simp] theorem det_coweightDiag (ϖ : Rˣ) (μ : Fin n → ℤ) :
    (coweightDiag ϖ μ).det = ϖ ^ (∑ i : Fin n, μ i) := by
  rw [coweightDiag_def, det_diagTorus]
  induction n with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, _root_.zpow_add, ih]

/-- Compatibility of `coweightDiag` with the mirabolic upper-left block embedding `glBlockSucc`. -/
@[scoped simp] theorem glBlockSucc_coweightDiag (ϖ : Rˣ) (μ : Fin m → ℤ) :
    TauCeti.glBlockSucc R m (coweightDiag ϖ μ) = coweightDiag ϖ (Fin.snoc μ 0) := by
  rw [coweightDiag_def, coweightDiag_def, diagTorus, TauCeti.glBlockSucc_diagGL]
  refine congrArg TauCeti.diagGL (funext fun i ↦ ?_)
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

/-- Group homomorphism extracting the diagonal unit coordinates of `upperBorelGL R n`. -/
def borelDiagUnit : upperBorelGL R n →* (Fin n → Rˣ) :=
  MulEquiv.piUnits.toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun b i ↦ ((b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i i
      map_one' := funext fun i ↦ by simp
      map_mul' := fun b₁ b₂ ↦ funext fun i ↦
        Matrix.mul_apply_diag_of_isUpperTriangular b₁.2 b₂.2 i }

/-- Coercion of `borelDiagUnit b i` to `R` is the `(i, i)` diagonal entry of `b`. -/
@[scoped simp] theorem coe_borelDiagUnit (b : upperBorelGL R n) (i : Fin n) :
    ((borelDiagUnit b i : Rˣ) : R) = ((b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i i := by
  simp [borelDiagUnit]

/-- `borelDiagUnit` is a left inverse to `diagTorus` on `Fin n → Rˣ`. -/
@[simp] theorem borelDiagUnit_diagTorus (t : Fin n → Rˣ) :
    borelDiagUnit ⟨diagTorus t, diagTorus_mem_upperBorelGL t⟩ = t :=
  funext fun _ ↦ Units.ext (by simp)

/-- The determinant of an upper-triangular Borel matrix is the product of its diagonal units. -/
theorem det_eq_prod_borelDiagUnit (b : upperBorelGL R n) :
    (b : GL (Fin n) R).det = ∏ i : Fin n, borelDiagUnit b i := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_of_isUpperTriangular b.2, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (coe_borelDiagUnit b i).symm

/-- Compatibility of `borelDiagUnit` with `glBlockSucc`. -/
theorem borelDiagUnit_glBlockSucc {b : GL (Fin m) R} (hb : b ∈ upperBorelGL R m) :
    borelDiagUnit ⟨TauCeti.glBlockSucc R m b, glBlockSucc_mem_upperBorelGL hb⟩ =
      Fin.snoc (borelDiagUnit ⟨b, hb⟩) 1 := by
  funext i
  apply Units.ext
  rw [coe_borelDiagUnit, TauCeti.coe_glBlockSucc]
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

variable (R n) in
/-- The upper unipotent radical $N_n(R) \le \mathrm{GL}_n(R)$ of upper-triangular matrices with
all diagonal entries equal to $1$. -/
def upperUnipotentGL : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular}
  one_mem' := Matrix.isUpperUnitriangular_one
  mul_mem' := by
    intro g h hg hh
    simpa only [Set.mem_ofPred_eq, Units.val_mul] using hg.mul hh
  inv_mem' := by
    intro g hg
    rw [Set.mem_ofPred_eq, Matrix.coe_units_inv]
    exact hg.inv

/-- Entrywise characterization of `upperUnipotentGL R n`: vanishing strictly below the diagonal and
equal to `1` along the diagonal. -/
@[scoped simp] theorem mem_upperUnipotentGL_iff {g : GL (Fin n) R} :
    g ∈ upperUnipotentGL R n ↔
      (∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) R) i j = 0) ∧
        ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) R) i i = 1 :=
  Matrix.isUpperUnitriangular_def (g : Matrix (Fin n) (Fin n) R)

/-- The upper unipotent radical is contained in the upper Borel subgroup. -/
theorem upperUnipotentGL_le_upperBorelGL :
    upperUnipotentGL R n ≤ upperBorelGL R n :=
  fun _ hu ↦ (mem_upperUnipotentGL_iff.mp hu).1

/-- An element of `upperBorelGL R n` lies in `upperUnipotentGL R n` iff its diagonal unit tuple
is trivial. -/
@[simp] theorem borelDiagUnit_eq_one_iff_mem_upperUnipotentGL (b : upperBorelGL R n) :
    borelDiagUnit b = 1 ↔ (b : GL (Fin n) R) ∈ upperUnipotentGL R n := by
  rw [mem_upperUnipotentGL_iff]
  constructor
  · intro hb
    refine ⟨b.2, fun i ↦ ?_⟩
    have hi := congrArg Units.val (congrFun hb i)
    simpa only [coe_borelDiagUnit, Pi.one_apply, Units.val_one] using hi
  · rintro ⟨_, hdiag⟩
    funext i
    apply Units.ext
    simpa only [coe_borelDiagUnit, Pi.one_apply, Units.val_one] using hdiag i

/-- Canonical Levi factorization $b = u \cdot \mathrm{diagTorus}(d)$ of any $b \in B_n(R)$ with
$u = b \cdot \mathrm{diagTorus}(d)^{-1} \in N_n(R)$ and $d_i = b_{i,i}$. -/
theorem eq_upperUnipotent_mul_diagTorus {b : GL (Fin n) R} (hb : b ∈ upperBorelGL R n) :
    b * (diagTorus (borelDiagUnit ⟨b, hb⟩))⁻¹ ∈ upperUnipotentGL R n ∧
      b = (b * (diagTorus (borelDiagUnit ⟨b, hb⟩))⁻¹) * diagTorus (borelDiagUnit ⟨b, hb⟩) := by
  set d := borelDiagUnit ⟨b, hb⟩
  have hmemB : b * (diagTorus d)⁻¹ ∈ upperBorelGL R n :=
    mul_mem hb (inv_mem (diagTorus_mem_upperBorelGL d))
  refine ⟨?_, (inv_mul_cancel_right b (diagTorus d)).symm⟩
  rw [← borelDiagUnit_eq_one_iff_mem_upperUnipotentGL ⟨b * (diagTorus d)⁻¹, hmemB⟩]
  have hsub : (⟨b * (diagTorus d)⁻¹, hmemB⟩ : upperBorelGL R n) =
      ⟨b, hb⟩ * (⟨diagTorus d, diagTorus_mem_upperBorelGL d⟩)⁻¹ :=
    Subtype.ext rfl
  rw [hsub, map_mul, map_inv, borelDiagUnit_diagTorus, mul_inv_cancel]

/-- Unique Levi decomposition $B_n(R) = N_n(R) \cdot T_n(R)$: every upper-triangular Borel element
factors uniquely as $u \cdot \mathrm{diagTorus}(d)$ with $u \in N_n(R)$ and
$d : \mathrm{Fin}\,n \to R^\times$. -/
theorem existsUnique_upperUnipotent_mul_diagTorus {b : GL (Fin n) R}
    (hb : b ∈ upperBorelGL R n) :
    ∃! p : upperUnipotentGL R n × (Fin n → Rˣ),
      b = (p.1 : GL (Fin n) R) * diagTorus p.2 := by
  obtain ⟨hu, hfac⟩ := eq_upperUnipotent_mul_diagTorus hb
  refine ⟨(⟨b * (diagTorus (borelDiagUnit ⟨b, hb⟩))⁻¹, hu⟩, borelDiagUnit ⟨b, hb⟩), hfac, ?_⟩
  rintro ⟨⟨u', hu'⟩, d'⟩ hbd'
  have hu'B : u' ∈ upperBorelGL R n := upperUnipotentGL_le_upperBorelGL hu'
  have hb_eq : (⟨b, hb⟩ : upperBorelGL R n) =
      ⟨u', hu'B⟩ * ⟨diagTorus d', diagTorus_mem_upperBorelGL d'⟩ :=
    Subtype.ext hbd'
  have hd' : d' = borelDiagUnit ⟨b, hb⟩ := by
    have hdiag := congrArg borelDiagUnit hb_eq
    have hu1 : borelDiagUnit ⟨u', hu'B⟩ = 1 :=
      (borelDiagUnit_eq_one_iff_mem_upperUnipotentGL ⟨u', hu'B⟩).mpr hu'
    rw [map_mul, hu1, one_mul, borelDiagUnit_diagTorus] at hdiag
    exact hdiag.symm
  refine Prod.ext (Subtype.ext ?_) hd'
  have hbd_val : b = u' * diagTorus (borelDiagUnit ⟨b, hb⟩) := by
    rw [← hd']
    exact hbd'
  exact eq_mul_inv_of_mul_eq hbd_val.symm

/-- Left multiplication by an element of `upperUnipotentGL R (n + 1)` leaves the bottom row
`Fin.last n` of any matrix in `GL (Fin (n + 1)) R` pointwise unchanged. -/
@[scoped simp] theorem upperUnipotentGL_mul_apply_last {u : GL (Fin (n + 1)) R}
    (hu : u ∈ upperUnipotentGL R (n + 1)) (g : GL (Fin (n + 1)) R) (j : Fin (n + 1)) :
    ((u * g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j := by
  obtain ⟨hutri, hudiag⟩ := mem_upperUnipotentGL_iff.mp hu
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · rw [hudiag (Fin.last n), one_mul]
  · intro l _ hl
    rw [hutri (Fin.last n) l (Fin.lt_last_iff_ne_last.mpr hl), zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ (Fin.last n)))

end RingSubgroups

/-! ### Integral Subgroup and Non-Archimedean Iwasawa Decomposition -/

section ValuativeField

variable {K : Type*} [Field K] [ValuativeRel K] {n m : ℕ}

variable (K n) in
/-- Maximal compact integral subgroup $K_0 = \mathrm{GL}_n(\mathcal{O}_K) \le \mathrm{GL}_n(K)$,
defined as the image of `GL (Fin n) 𝒪[K]` under entrywise subtype coercion `𝒪[K] →+* K`. -/
noncomputable def integralGL : Subgroup (GL (Fin n) K) :=
  MonoidHom.range (Matrix.GeneralLinearGroup.map 𝒪[K].subtype)

/-- Membership in `integralGL K n` as the range of `Matrix.GeneralLinearGroup.map 𝒪[K].subtype`. -/
theorem mem_integralGL_iff_exists {g : GL (Fin n) K} :
    g ∈ integralGL K n ↔
      ∃ k₀ : GL (Fin n) 𝒪[K], Matrix.GeneralLinearGroup.map 𝒪[K].subtype k₀ = g :=
  MonoidHom.mem_range

/-- Entrywise characterization of `integralGL K n`: `g ∈ GL_n(𝒪[K])` if and only if all entries
of both `g` and `g⁻¹` lie in the valuation ring `𝒪[K]`. -/
theorem mem_integralGL_iff {g : GL (Fin n) K} :
    g ∈ integralGL K n ↔
      (∀ i j : Fin n, (g : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K]) ∧
        ∀ i j : Fin n, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K] := by
  constructor
  · rintro ⟨k₀, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
      exact (k₀ i j).2
    · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
      exact ((k₀⁻¹ : GL (Fin n) 𝒪[K]) i j).2
  · rintro ⟨hg, hginv⟩
    let M : Matrix (Fin n) (Fin n) 𝒪[K] := Matrix.of fun i j ↦ ⟨(g : Matrix _ _ K) i j, hg i j⟩
    let Minv : Matrix (Fin n) (Fin n) 𝒪[K] :=
      Matrix.of fun i j ↦ ⟨((g⁻¹ : GL (Fin n) K) : Matrix _ _ K) i j, hginv i j⟩
    have hmul : M * Minv = 1 := by
      ext i j
      change 𝒪[K].subtype ((M * Minv) i j) =
        𝒪[K].subtype ((1 : Matrix (Fin n) (Fin n) 𝒪[K]) i j)
      simpa only [M, Minv, Matrix.mul_apply, map_sum, Matrix.of_apply, map_mul,
        Subring.coe_subtype, Matrix.one_apply, apply_ite 𝒪[K].subtype, map_one, map_zero] using
        congrFun (congrFun g.mul_inv i) j
    have hinv_mul : Minv * M = 1 := by
      ext i j
      change 𝒪[K].subtype ((Minv * M) i j) =
        𝒪[K].subtype ((1 : Matrix (Fin n) (Fin n) 𝒪[K]) i j)
      simpa only [M, Minv, Matrix.mul_apply, map_sum, Matrix.of_apply, map_mul,
        Subring.coe_subtype, Matrix.one_apply, apply_ite 𝒪[K].subtype, map_one, map_zero] using
        congrFun (congrFun g.inv_mul i) j
    exact ⟨⟨M, Minv, hmul, hinv_mul⟩, Units.ext (Matrix.ext fun _ _ ↦ rfl)⟩

/-- Every permutation matrix lies in `integralGL K n`. -/
theorem permutationGL_mem_integralGL (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := K) σ ∈ integralGL K n :=
  ⟨TauCeti.permutationGL (k := 𝒪[K]) σ, TauCeti.map_permutationGL 𝒪[K].subtype σ⟩

/-- Every elementary transvection `1 + c E_{i,j}` with parameter `c ∈ 𝒪[K]` lies in
`integralGL K n`. -/
theorem transvectionUnit_mem_integralGL {i j : Fin n} (hij : i ≠ j) {c : K} (hc : c ∈ 𝒪[K]) :
    TauCeti.transvectionUnit hij c ∈ integralGL K n :=
  ⟨TauCeti.transvectionUnit hij (⟨c, hc⟩ : 𝒪[K]),
    TauCeti.map_transvectionUnit 𝒪[K].subtype hij (⟨c, hc⟩ : 𝒪[K])⟩

/-- The mirabolic block embedding `glBlockSucc` carries `integralGL K m` into
`integralGL K (m + 1)`. -/
theorem glBlockSucc_mem_integralGL {k : GL (Fin m) K} (hk : k ∈ integralGL K m) :
    TauCeti.glBlockSucc K m k ∈ integralGL K (m + 1) := by
  obtain ⟨k₀, rfl⟩ := hk
  refine ⟨TauCeti.glBlockSucc 𝒪[K] m k₀, ?_⟩
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_map_apply, TauCeti.coe_glBlockSucc, TauCeti.coe_glBlockSucc,
    Matrix.map_blockSucc, Matrix.GeneralLinearGroup.val_map_apply]

/-- A diagonal torus matrix `diagTorus t` belongs to `integralGL K n` if and only if every
diagonal coordinate has multiplicative valuation `1`. -/
theorem diagTorus_mem_integralGL_iff (t : Fin n → Kˣ) :
    diagTorus t ∈ integralGL K n ↔ ∀ i : Fin n, valuation K (t i : K) = 1 := by
  rw [mem_integralGL_iff]
  constructor
  · rintro ⟨hg, hginv⟩ i
    have hle1 : valuation K (t i : K) ≤ 1 := by
      have hi := hg i i
      rw [diagTorus_apply, ite_eq_left rfl] at hi
      exact (Valuation.mem_integer_iff (valuation K) _).mp hi
    have hinv_le1 : (valuation K (t i : K))⁻¹ ≤ 1 := by
      have hi := hginv i i
      rw [← map_inv, diagTorus_apply, ite_eq_left rfl, Pi.inv_apply, Units.val_inv_eq_inv_val] at hi
      simpa only [map_inv₀] using (Valuation.mem_integer_iff (valuation K) _).mp hi
    have hvpos : 0 < valuation K (t i : K) :=
      zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr (t i).ne_zero)
    exact le_antisymm hle1 (by
      have hmul := mul_le_mul_of_nonneg_right hinv_le1 hvpos.le
      rwa [inv_mul_cancel₀ hvpos.ne', one_mul] at hmul)
  · intro hv
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [diagTorus_apply]
      split_ifs with hij
      · exact (Valuation.mem_integer_iff (valuation K) _).mpr (hv i).le
      · exact 𝒪[K].zero_mem
    · rw [← map_inv, diagTorus_apply]
      split_ifs with hij
      · rw [Pi.inv_apply, Units.val_inv_eq_inv_val]
        refine (Valuation.mem_integer_iff (valuation K) _).mpr ?_
        rw [map_inv₀, hv i, inv_one]
      · exact 𝒪[K].zero_mem

/-- The intersection `upperBorelGL K n ⊓ integralGL K n` is precisely the image of
`upperBorelGL 𝒪[K] n` under `Matrix.GeneralLinearGroup.map 𝒪[K].subtype`. -/
theorem upperBorelGL_inf_integralGL_eq_map :
    upperBorelGL K n ⊓ integralGL K n =
      (upperBorelGL 𝒪[K] n).map (Matrix.GeneralLinearGroup.map 𝒪[K].subtype) := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_map]
  constructor
  · rintro ⟨hgB, ⟨k₀, rfl⟩⟩
    refine ⟨k₀, ?_, rfl⟩
    rw [mem_upperBorelGL_iff]
    intro i j hji
    apply Subtype.ext
    simpa only [Matrix.GeneralLinearGroup.map_apply, Subring.coe_subtype, ZeroMemClass.coe_zero]
      using hgB hji
  · rintro ⟨k₀, hk₀B, rfl⟩
    refine ⟨?_, ⟨k₀, rfl⟩⟩
    rw [mem_upperBorelGL_iff]
    intro i j hji
    rw [Matrix.GeneralLinearGroup.map_apply, hk₀B hji, map_zero]

/-- Every diagonal unit of an element in `upperBorelGL K n ⊓ integralGL K n` has multiplicative
valuation `1`. -/
theorem valuation_borelDiagUnit_eq_one_of_mem_integralGL (b : upperBorelGL K n)
    (hbK : (b : GL (Fin n) K) ∈ integralGL K n) (i : Fin n) :
    valuation K (borelDiagUnit b i : K) = 1 := by
  obtain ⟨hg, hginv⟩ := mem_integralGL_iff.mp hbK
  have hle1 : valuation K (borelDiagUnit b i : K) ≤ 1 := by
    rw [coe_borelDiagUnit]
    exact (Valuation.mem_integer_iff (valuation K) _).mp (hg i i)
  have hinv_le1 : (valuation K (borelDiagUnit b i : K))⁻¹ ≤ 1 := by
    have hbinv : (((b⁻¹ : upperBorelGL K n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i ∈
        𝒪[K] := hginv i i
    have hcoe : (((b⁻¹ : upperBorelGL K n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i i =
        (((borelDiagUnit b i)⁻¹ : Kˣ) : K) := by
      rw [← coe_borelDiagUnit b⁻¹ i, map_inv, Pi.inv_apply]
    rw [hcoe, Units.val_inv_eq_inv_val] at hbinv
    simpa only [map_inv₀] using (Valuation.mem_integer_iff (valuation K) _).mp hbinv
  have hvpos : 0 < valuation K (borelDiagUnit b i : K) :=
    zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr (borelDiagUnit b i).ne_zero)
  exact le_antisymm hle1 (by
    have hmul := mul_le_mul_of_nonneg_right hinv_le1 hvpos.le
    rwa [inv_mul_cancel₀ hvpos.ne', one_mul] at hmul)

/-- Nilpotent bottom-row matrix over a commutative ring `A`, supported strictly on the first `m`
entries of row `Fin.last m`. -/
private def bottomRowNilMat {A : Type*} [CommRing A] {m : ℕ}
    (q : Fin m → A) : Matrix (Fin (m + 1)) (Fin (m + 1)) A :=
  Matrix.of (Fin.snoc (fun _ : Fin m ↦ (0 : Fin (m + 1) → A)) (Fin.snoc q 0))

private lemma bottomRowNilMat_mul {A : Type*} [CommRing A] {m : ℕ}
    (q₁ q₂ : Fin m → A) : bottomRowNilMat q₁ * bottomRowNilMat q₂ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last => simp [bottomRowNilMat]
  | cast i' => simp [bottomRowNilMat]

private lemma bottomRowNilMat_add_neg {A : Type*} [CommRing A] {m : ℕ}
    (q : Fin m → A) : bottomRowNilMat q + bottomRowNilMat (-q) = 0 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [bottomRowNilMat]
    | cast j' => simp [bottomRowNilMat]
  | cast i' => simp [bottomRowNilMat]

/-- Invertible bottom-row elimination matrix `1 + bottomRowNilMat q ∈ GL (Fin (m + 1)) A`. -/
private def bottomRowElimGL {A : Type*} [CommRing A] {m : ℕ}
    (q : Fin m → A) : GL (Fin (m + 1)) A where
  val := 1 + bottomRowNilMat q
  inv := 1 + bottomRowNilMat (-q)
  val_inv := by
    have hneg : bottomRowNilMat (-q) + bottomRowNilMat q = 0 := by
      simpa only [neg_neg] using bottomRowNilMat_add_neg (-q)
    rw [add_mul, one_mul, mul_add, mul_one, bottomRowNilMat_mul, add_zero, add_assoc, hneg,
      add_zero]
  inv_val := by
    rw [add_mul, one_mul, mul_add, mul_one, bottomRowNilMat_mul, add_zero, add_assoc,
      bottomRowNilMat_add_neg, add_zero]

private lemma mul_bottomRowElimGL_last_last (g : GL (Fin (m + 1)) K) (q : Fin m → 𝒪[K]) :
    ((g * Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
        GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        (Fin.last m) (Fin.last m) =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin m,
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) i.castSucc *
        (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) K) i.castSucc (Fin.last m) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h0 : (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K) i.castSucc (Fin.last m) = 0 := by
      simp [bottomRowElimGL, bottomRowNilMat, (Fin.castSucc_lt_last i).ne]
    rw [h0, mul_zero]
  have hlast : (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) = 1 := by
    simp [bottomRowElimGL, bottomRowNilMat]
  rw [hsum, zero_add, hlast, mul_one]

private lemma mul_bottomRowElimGL_last_castSucc (g : GL (Fin (m + 1)) K) (q : Fin m → 𝒪[K])
    (r : Fin m) :
    ((g * Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
        GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        (Fin.last m) r.castSucc =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) r.castSucc +
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) * (q r : K) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin m,
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) i.castSucc *
        (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) K) i.castSucc r.castSucc =
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) r.castSucc := by
    rw [Finset.sum_eq_single r]
    · have hrr : (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) K) r.castSucc r.castSucc = 1 := by
        simp [bottomRowElimGL, bottomRowNilMat]
      rw [hrr, mul_one]
    · intro i _ hir
      have hir' : i.castSucc ≠ r.castSucc := Fin.castSucc_inj.not.mpr hir
      have h0 : (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) K) i.castSucc r.castSucc = 0 := by
        simp [bottomRowElimGL, bottomRowNilMat, hir']
      rw [h0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ r))
  have hlast : (Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) r.castSucc = (q r : K) := by
    simp [bottomRowElimGL, bottomRowNilMat, (Fin.castSucc_lt_last r).ne']
  rw [hsum, hlast]

/-- Extract the invertible upper-left `m × m` block of a matrix `g ∈ GL_{m+1}(K)` whose bottom row
vanishes outside `(Fin.last m, Fin.last m)`. -/
private noncomputable def upperLeftGLOfBottomZero (g : GL (Fin (m + 1)) K)
    (hzero : ∀ j : Fin m,
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) j.castSucc = 0)
    (hc : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) ≠ 0) :
    GL (Fin m) K := by
  have hinv_zero : ∀ j : Fin m,
      ((g⁻¹ : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
        (Fin.last m) j.castSucc = 0 := by
    intro j
    have h1 := congrFun (congrFun g.mul_inv (Fin.last m)) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'] at h1
    have hsum0 : ∑ i : Fin m,
        (g : Matrix _ _ K) (Fin.last m) i.castSucc *
          ((g⁻¹ : GL (Fin (m + 1)) K) : Matrix _ _ K) i.castSucc j.castSucc = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hzero i, zero_mul]
    rw [hsum0, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc
  refine
    { val := (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix Fin.castSucc Fin.castSucc
      inv := ((g⁻¹ : GL (Fin (m + 1)) K) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K).submatrix Fin.castSucc Fin.castSucc
      val_inv := ?_
      inv_val := ?_ }
  · ext i j
    have h1 := congrFun (congrFun g.mul_inv i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hinv_zero j, mul_zero, add_zero] at h1
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, Fin.castSucc_inj]
      using h1
  · ext i j
    have h1 := congrFun (congrFun g.inv_mul i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hzero j, mul_zero, add_zero] at h1
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, Fin.castSucc_inj]
      using h1

/-- **Unconditional Non-Archimedean Iwasawa Decomposition**
$\mathrm{GL}_n(K) = B_n(K) \cdot \mathrm{GL}_n(\mathcal{O}_K)$: for every $n \ge 0$ and every
$g \in \mathrm{GL}_n(K)$ over a valuative field $K$, there exist $b \in \mathrm{upperBorelGL}\,K\,n$
and $k \in \mathrm{integralGL}\,K\,n$ such that $g = b \cdot k$. -/
theorem exists_mem_upperBorelGL_mul_mem_integralGL (g : GL (Fin n) K) :
    ∃ b ∈ upperBorelGL K n, ∃ k ∈ integralGL K n, g = b * k := by
  induction n with
  | zero =>
    refine ⟨1, one_mem _, 1, one_mem _, ?_⟩
    apply Units.ext
    ext i
    exact i.elim0
  | succ m ih =>
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (m + 1) ↦
        valuation K ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) j))
      Finset.univ_nonempty
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j₀ (Fin.last m)
    let p : GL (Fin (m + 1)) K := TauCeti.permutationGL (k := K) σ
    have hp : p ∈ integralGL K (m + 1) := permutationGL_mem_integralGL σ
    let g₁ : GL (Fin (m + 1)) K := g * p
    set c : K := (g₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m)
    have hc_eq : c = (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) j₀ := by
      simp [c, g₁, p, σ]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hall0 : ∀ j : Fin (m + 1),
          (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) j = 0 := by
        intro j
        have hvj : valuation K ((g : Matrix _ _ K) (Fin.last m) j) ≤ 0 := by
          have hm := hj₀ j (Finset.mem_univ j)
          rwa [← hc_eq, hc0, map_zero] at hm
        exact (valuation K).zero_iff.mp (le_antisymm hvj zero_le)
      have h1 := congrFun (congrFun g.mul_inv (Fin.last m)) (Fin.last m)
      simp [Matrix.mul_apply, hall0] at h1
    have hvc_pos : 0 < valuation K c :=
      zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr hc_ne)
    have hq_int : ∀ r : Fin m,
        -((g₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) r.castSucc / c) ∈ 𝒪[K] := by
      intro r
      rw [Valuation.mem_integer_iff, Valuation.map_neg, map_div₀, div_le_one₀ hvc_pos, hc_eq]
      simpa only [g₁, p, TauCeti.coe_mul_permutationGL_apply] using
        hj₀ (σ r.castSucc) (Finset.mem_univ _)
    let q : Fin m → 𝒪[K] := fun r ↦ ⟨_, hq_int r⟩
    let e : GL (Fin (m + 1)) K := Matrix.GeneralLinearGroup.map 𝒪[K].subtype (bottomRowElimGL q)
    have he : e ∈ integralGL K (m + 1) := ⟨bottomRowElimGL q, rfl⟩
    let g₂ : GL (Fin (m + 1)) K := g₁ * e
    have hg₂_zero : ∀ r : Fin m,
        (g₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) r.castSucc = 0 := by
      intro r
      rw [mul_bottomRowElimGL_last_castSucc]
      change (g₁ : Matrix _ _ K) (Fin.last m) r.castSucc +
          c * (-((g₁ : Matrix _ _ K) (Fin.last m) r.castSucc / c)) = 0
      rw [mul_neg, mul_div_cancel₀ _ hc_ne, add_neg_cancel]
    have hg₂_last : (g₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) = c :=
      mul_bottomRowElimGL_last_last g₁ q
    have hg₂_last_ne :
        (g₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (Fin.last m) (Fin.last m) ≠ 0 := by
      rwa [hg₂_last]
    let a : GL (Fin m) K := upperLeftGLOfBottomZero g₂ hg₂_zero hg₂_last_ne
    obtain ⟨b', hb', k', hk', ha_eq⟩ := ih a
    let k_lift : GL (Fin (m + 1)) K := TauCeti.glBlockSucc K m k'
    have hk_lift : k_lift ∈ integralGL K (m + 1) := glBlockSucc_mem_integralGL hk'
    let b : GL (Fin (m + 1)) K := g₂ * k_lift⁻¹
    have hb : b ∈ upperBorelGL K (m + 1) := by
      rw [mem_upperBorelGL_iff]
      intro i j hji
      have hk_inv : k_lift⁻¹ = TauCeti.glBlockSucc K m k'⁻¹ := (map_inv _ k').symm
      change ((g₂ * k_lift⁻¹ : GL (Fin (m + 1)) K) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j = 0
      rw [hk_inv, Units.val_mul, TauCeti.coe_glBlockSucc, Matrix.mul_apply, Fin.sum_univ_castSucc]
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (hji.trans_le (Fin.le_last i)).ne
      rw [Matrix.blockSucc_last_castSucc, mul_zero, add_zero]
      induction i using Fin.lastCases with
      | last =>
        apply Finset.sum_eq_zero
        intro l _
        rw [hg₂_zero l, zero_mul]
      | cast i' =>
        have hji' : j' < i' := Fin.castSucc_lt_castSucc_iff.mp hji
        have hb'_eq : b' = a * k'⁻¹ := eq_mul_inv_of_mul_eq ha_eq.symm
        have hentry : (b' : Matrix (Fin m) (Fin m) K) i' j' = 0 := hb' hji'
        rw [hb'_eq, Units.val_mul, Matrix.mul_apply] at hentry
        simpa only [Matrix.blockSucc_castSucc_castSucc, a, upperLeftGLOfBottomZero,
          Matrix.submatrix_apply] using hentry
    refine ⟨b, hb, k_lift * (p * e)⁻¹, mul_mem hk_lift (inv_mem (mul_mem hp he)), ?_⟩
    have hg₂_eq : g₂ = g * (p * e) := mul_assoc g p e
    calc
      g = g₂ * (p * e)⁻¹ := eq_mul_inv_of_mul_eq hg₂_eq.symm
      _ = (g₂ * k_lift⁻¹) * (k_lift * (p * e)⁻¹) := by group
      _ = b * (k_lift * (p * e)⁻¹) := rfl

/-- Set-product formulation of the non-Archimedean Iwasawa decomposition:
`(upperBorelGL K n : Set _) * (integralGL K n : Set _) = Set.univ`. -/
theorem upperBorelGL_mul_integralGL_eq_univ :
    (upperBorelGL K n : Set (GL (Fin n) K)) * (integralGL K n : Set (GL (Fin n) K)) = Set.univ := by
  ext g
  simp only [Set.mem_univ, iff_true, Set.mem_mul]
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_mem_upperBorelGL_mul_mem_integralGL g
  exact ⟨b, hb, k, hk, rfl⟩

end ValuativeField

/-! ### Normalized Valuation Coweight on a Non-Archimedean Local Field -/

section LocalFieldCoweight

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n m : ℕ}

/-- Every element of `integralGL K n` has determinant of normalized valuation `1`. -/
@[scoped simp] theorem normalizedValuation_det_of_mem_integralGL {k : GL (Fin n) K}
    (hk : k ∈ integralGL K n) : TauCeti.normalizedValuation K k.det = 1 := by
  rw [TauCeti.normalizedValuation_eq_one_iff]
  obtain ⟨k₀, rfl⟩ := hk
  rw [Matrix.GeneralLinearGroup.map_det]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation K))).mp k₀.det.isUnit

/-- Every diagonal unit of an element in `upperBorelGL K n ⊓ integralGL K n` has normalized
valuation `1`. -/
@[scoped simp] theorem normalizedValuation_borelDiagUnit_of_mem_integralGL (b : upperBorelGL K n)
    (hbK : (b : GL (Fin n) K) ∈ integralGL K n) (i : Fin n) :
    TauCeti.normalizedValuation K (borelDiagUnit b i) = 1 :=
  (TauCeti.normalizedValuation_eq_one_iff _).mpr
    (valuation_borelDiagUnit_eq_one_of_mem_integralGL b hbK i)

/-- **Iwasawa Coweight Well-Definedness**: if $b_1 k_1 = b_2 k_2$ with $b_1, b_2 \in B_n(K)$ and
$k_1, k_2 \in \mathrm{GL}_n(\mathcal{O}_K)$, then for every $i$, the diagonal units of $b_1$ and
$b_2$ have identical `TauCeti.normalizedValuation`. -/
theorem normalizedValuation_borelDiagUnit_eq_of_mul_eq (b₁ b₂ : upperBorelGL K n)
    {k₁ k₂ : GL (Fin n) K} (hk₁ : k₁ ∈ integralGL K n) (hk₂ : k₂ ∈ integralGL K n)
    (heq : (b₁ : GL (Fin n) K) * k₁ = (b₂ : GL (Fin n) K) * k₂) (i : Fin n) :
    TauCeti.normalizedValuation K (borelDiagUnit b₁ i) =
      TauCeti.normalizedValuation K (borelDiagUnit b₂ i) := by
  have hrel : ((b₂⁻¹ * b₁ : upperBorelGL K n) : GL (Fin n) K) = k₂ * k₁⁻¹ := by
    change (b₂ : GL (Fin n) K)⁻¹ * (b₁ : GL (Fin n) K) = k₂ * k₁⁻¹
    calc
      (b₂ : GL (Fin n) K)⁻¹ * (b₁ : GL (Fin n) K) =
          (b₂ : GL (Fin n) K)⁻¹ * ((b₁ : GL (Fin n) K) * k₁) * k₁⁻¹ := by group
      _ = (b₂ : GL (Fin n) K)⁻¹ * ((b₂ : GL (Fin n) K) * k₂) * k₁⁻¹ := by rw [heq]
      _ = k₂ * k₁⁻¹ := by group
  have hmemK : ((b₂⁻¹ * b₁ : upperBorelGL K n) : GL (Fin n) K) ∈ integralGL K n := by
    rw [hrel]
    exact mul_mem hk₂ (inv_mem hk₁)
  have hv1 := normalizedValuation_borelDiagUnit_of_mem_integralGL (b₂⁻¹ * b₁) hmemK i
  rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, inv_mul_eq_one] at hv1
  exact hv1.symm

variable (K) in
/-- Canonical Iwasawa valuation coweight $\lambda_K : \mathrm{GL}_n(K) \to \mathbb{Z}^n$
sending $g = b \cdot k$ ($b \in B_n(K)$, $k \in \mathrm{GL}_n(\mathcal{O}_K)$) to the tuple of
additive normalized valuations $i \mapsto v_K(b_{i,i})$. -/
noncomputable def iwasawaCoweight (g : GL (Fin n) K) : Fin n → ℤ :=
  let b : GL (Fin n) K := (exists_mem_upperBorelGL_mul_mem_integralGL g).choose
  let hb : b ∈ upperBorelGL K n := (exists_mem_upperBorelGL_mul_mem_integralGL g).choose_spec.1
  fun i ↦ (TauCeti.normalizedValuation K (borelDiagUnit ⟨b, hb⟩ i)).toAdd

/-- Uniqueness / characterization of `iwasawaCoweight K g` on any Iwasawa factorization `g = b * k`
with `b ∈ upperBorelGL K n` and `k ∈ integralGL K n`. -/
theorem iwasawaCoweight_eq_of_eq_mul {g b k : GL (Fin n) K}
    (hb : b ∈ upperBorelGL K n) (hk : k ∈ integralGL K n) (hgk : g = b * k) :
    iwasawaCoweight K g =
      fun i ↦ (TauCeti.normalizedValuation K (borelDiagUnit ⟨b, hb⟩ i)).toAdd := by
  let b₀ : GL (Fin n) K := (exists_mem_upperBorelGL_mul_mem_integralGL g).choose
  have hb₀ : b₀ ∈ upperBorelGL K n := (exists_mem_upperBorelGL_mul_mem_integralGL g).choose_spec.1
  obtain ⟨k₀, hk₀, hg₀⟩ := (exists_mem_upperBorelGL_mul_mem_integralGL g).choose_spec.2
  funext i
  change (TauCeti.normalizedValuation K (borelDiagUnit ⟨b₀, hb₀⟩ i)).toAdd = _
  rw [normalizedValuation_borelDiagUnit_eq_of_mul_eq ⟨b₀, hb₀⟩ ⟨b, hb⟩ hk₀ hk
    (hg₀.symm.trans hgk) i]

/-- On an element `b ∈ upperBorelGL K n`, `iwasawaCoweight K b` reads off the additive normalized
valuations of its diagonal entries. -/
theorem iwasawaCoweight_of_mem_upperBorelGL {b : GL (Fin n) K} (hb : b ∈ upperBorelGL K n) :
    iwasawaCoweight K b =
      fun i ↦ (TauCeti.normalizedValuation K (borelDiagUnit ⟨b, hb⟩ i)).toAdd :=
  iwasawaCoweight_eq_of_eq_mul hb (one_mem _) (mul_one b).symm

/-- The identity matrix has zero Iwasawa coweight. -/
@[simp] theorem iwasawaCoweight_one : iwasawaCoweight K (1 : GL (Fin n) K) = 0 := by
  rw [iwasawaCoweight_of_mem_upperBorelGL (one_mem _)]
  funext i
  have h1 : (⟨(1 : GL (Fin n) K), one_mem _⟩ : upperBorelGL K n) = 1 := rfl
  rw [h1, map_one, Pi.one_apply, map_one, toAdd_one, Pi.zero_apply]

/-- Every matrix in `integralGL K n` has zero Iwasawa coweight. -/
theorem iwasawaCoweight_eq_zero_of_mem_integralGL {k : GL (Fin n) K} (hk : k ∈ integralGL K n) :
    iwasawaCoweight K k = 0 := by
  rw [iwasawaCoweight_eq_of_eq_mul (one_mem _) hk (one_mul k).symm]
  funext i
  have h1 : (⟨(1 : GL (Fin n) K), one_mem _⟩ : upperBorelGL K n) = 1 := rfl
  rw [h1, map_one, Pi.one_apply, map_one, toAdd_one, Pi.zero_apply]

/-- Right-`integralGL` invariance of `iwasawaCoweight`. -/
@[simp] theorem iwasawaCoweight_mul_integralGL (g : GL (Fin n) K) {k : GL (Fin n) K}
    (hk : k ∈ integralGL K n) : iwasawaCoweight K (g * k) = iwasawaCoweight K g := by
  obtain ⟨b, hb, k₀, hk₀, rfl⟩ := exists_mem_upperBorelGL_mul_mem_integralGL g
  rw [mul_assoc, iwasawaCoweight_eq_of_eq_mul hb (mul_mem hk₀ hk) rfl,
    iwasawaCoweight_eq_of_eq_mul hb hk₀ rfl]

/-- Left-`upperUnipotentGL` invariance of `iwasawaCoweight`. -/
@[simp] theorem iwasawaCoweight_upperUnipotent_mul {u : GL (Fin n) K}
    (hu : u ∈ upperUnipotentGL K n) (g : GL (Fin n) K) :
    iwasawaCoweight K (u * g) = iwasawaCoweight K g := by
  obtain ⟨b, hb, k₀, hk₀, rfl⟩ := exists_mem_upperBorelGL_mul_mem_integralGL g
  have huB : u ∈ upperBorelGL K n := upperUnipotentGL_le_upperBorelGL hu
  rw [← mul_assoc, iwasawaCoweight_eq_of_eq_mul (mul_mem huB hb) hk₀ rfl,
    iwasawaCoweight_eq_of_eq_mul hb hk₀ rfl]
  have hsub : (⟨u * b, mul_mem huB hb⟩ : upperBorelGL K n) = ⟨u, huB⟩ * ⟨b, hb⟩ := rfl
  have hu1 : borelDiagUnit ⟨u, huB⟩ = 1 :=
    (borelDiagUnit_eq_one_iff_mem_upperUnipotentGL ⟨u, huB⟩).mpr hu
  funext i
  rw [hsub, map_mul, hu1, one_mul]

/-- Left-translation by `diagTorus t` shifts `iwasawaCoweight` by the valuations of `t`. -/
theorem iwasawaCoweight_diagTorus_mul (t : Fin n → Kˣ) (g : GL (Fin n) K) :
    iwasawaCoweight K (diagTorus t * g) =
      fun i ↦ (TauCeti.normalizedValuation K (t i)).toAdd + iwasawaCoweight K g i := by
  obtain ⟨b, hb, k₀, hk₀, rfl⟩ := exists_mem_upperBorelGL_mul_mem_integralGL g
  have htB : diagTorus t ∈ upperBorelGL K n := diagTorus_mem_upperBorelGL t
  rw [← mul_assoc, iwasawaCoweight_eq_of_eq_mul (mul_mem htB hb) hk₀ rfl,
    iwasawaCoweight_eq_of_eq_mul hb hk₀ rfl]
  have hsub : (⟨diagTorus t * b, mul_mem htB hb⟩ : upperBorelGL K n) =
      ⟨diagTorus t, htB⟩ * ⟨b, hb⟩ := rfl
  funext i
  rw [hsub, map_mul, borelDiagUnit_diagTorus, Pi.mul_apply, map_mul, toAdd_mul]

/-- `iwasawaCoweight` on `diagTorus t` equals the coordinate normalized valuations of `t`. -/
@[simp] theorem iwasawaCoweight_diagTorus (t : Fin n → Kˣ) :
    iwasawaCoweight K (diagTorus t) = fun i ↦ (TauCeti.normalizedValuation K (t i)).toAdd := by
  simpa only [mul_one, iwasawaCoweight_one, Pi.zero_apply, add_zero] using
    iwasawaCoweight_diagTorus_mul t (1 : GL (Fin n) K)

/-- For any uniformizer `ϖ` of `K`, `iwasawaCoweight K (coweightDiag ϖ μ) = μ`. -/
theorem iwasawaCoweight_coweightDiag {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) (μ : Fin n → ℤ) :
    iwasawaCoweight K (coweightDiag ϖ μ) = μ := by
  rw [coweightDiag_def, iwasawaCoweight_diagTorus]
  funext i
  rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one (TauCeti.isUniformizer_def ϖ |>.mp hϖ),
    toAdd_ofAdd]

/-- Left-translation by `coweightDiag ϖ μ` for a uniformizer `ϖ` adds `μ` to `iwasawaCoweight`. -/
theorem iwasawaCoweight_coweightDiag_mul {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    (μ : Fin n → ℤ) (g : GL (Fin n) K) :
    iwasawaCoweight K (coweightDiag ϖ μ * g) = μ + iwasawaCoweight K g := by
  rw [coweightDiag_def, iwasawaCoweight_diagTorus_mul]
  funext i
  rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one (TauCeti.isUniformizer_def ϖ |>.mp hϖ),
    toAdd_ofAdd, Pi.add_apply]

/-- **Refined Non-Archimedean Iwasawa Factorization** $G = N \cdot A_\varpi \cdot K_0$: for a
uniformizer $\varpi \in K^\times$, every $g \in \mathrm{GL}_n(K)$ factors as
$u \cdot \mathrm{coweightDiag}\,\varpi\,(\mathrm{iwasawaCoweight}\,K\,g) \cdot k$ with
$u \in N_n(K)$ and $k \in \mathrm{GL}_n(\mathcal{O}_K)$. -/
theorem exists_mem_upperUnipotent_coweightDiag_mem_integralGL {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) (g : GL (Fin n) K) :
    ∃ u ∈ upperUnipotentGL K n, ∃ k ∈ integralGL K n,
      g = u * coweightDiag ϖ (iwasawaCoweight K g) * k := by
  obtain ⟨b, hb, k₀, hk₀, hgb⟩ := exists_mem_upperBorelGL_mul_mem_integralGL g
  obtain ⟨hu, hbu⟩ := eq_upperUnipotent_mul_diagTorus hb
  set u : GL (Fin n) K := b * (diagTorus (borelDiagUnit ⟨b, hb⟩))⁻¹
  set d : Fin n → Kˣ := borelDiagUnit ⟨b, hb⟩
  set μ : Fin n → ℤ := iwasawaCoweight K g
  have hμ : μ = fun i ↦ (TauCeti.normalizedValuation K (d i)).toAdd :=
    iwasawaCoweight_eq_of_eq_mul hb hk₀ hgb
  let w : Fin n → Kˣ := fun i ↦ (ϖ ^ (μ i))⁻¹ * d i
  have hw_mem : diagTorus w ∈ integralGL K n := by
    rw [diagTorus_mem_integralGL_iff]
    intro i
    rw [← TauCeti.normalizedValuation_eq_one_iff]
    have hϖ1 := (TauCeti.isUniformizer_def ϖ).mp hϖ
    have hμi : μ i = (TauCeti.normalizedValuation K (d i)).toAdd := congrFun hμ i
    rw [map_mul, map_inv, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ1, hμi, ofAdd_toAdd,
      inv_mul_cancel]
  have hd_eq : diagTorus d = coweightDiag ϖ μ * diagTorus w := by
    rw [coweightDiag_def, ← map_mul]
    congr 1
    funext i
    exact (mul_inv_cancel_left (ϖ ^ (μ i)) (d i)).symm
  refine ⟨u, hu, diagTorus w * k₀, mul_mem hw_mem hk₀, ?_⟩
  calc
    g = b * k₀ := hgb
    _ = (u * diagTorus d) * k₀ := by rw [← hbu]
    _ = (u * (coweightDiag ϖ μ * diagTorus w)) * k₀ := by rw [hd_eq]
    _ = u * coweightDiag ϖ μ * (diagTorus w * k₀) := by group

/-- The sum of the coordinates of `iwasawaCoweight K g` equals the additive normalized valuation
of `g.det`. -/
theorem sum_iwasawaCoweight_eq_det (g : GL (Fin n) K) :
    ∑ i : Fin n, iwasawaCoweight K g i = (TauCeti.normalizedValuation K g.det).toAdd := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_mem_upperBorelGL_mul_mem_integralGL g
  rw [iwasawaCoweight_eq_of_eq_mul hb hk rfl, map_mul, map_mul,
    normalizedValuation_det_of_mem_integralGL hk, mul_one,
    det_eq_prod_borelDiagUnit ⟨b, hb⟩, map_prod]
  induction n with
  | zero => simp
  | succ l ih =>
    -- Evaluate `toAdd` across `Finset.univ` product by induction along `Finset.cons`
    have htoAdd : ∀ (s : Finset (Fin (l + 1))) (f : Fin (l + 1) → Multiplicative ℤ),
        (∏ i ∈ s, f i).toAdd = ∑ i ∈ s, (f i).toAdd := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat iht => rw [Finset.prod_cons, Finset.sum_cons, toAdd_mul, iht]
    exact (htoAdd Finset.univ _).symm

/-- Compatibility of `iwasawaCoweight` with the mirabolic block embedding `glBlockSucc`. -/
@[simp]
theorem iwasawaCoweight_glBlockSucc (h : GL (Fin m) K) :
    iwasawaCoweight K (TauCeti.glBlockSucc K m h) = Fin.snoc (iwasawaCoweight K h) 0 := by
  obtain ⟨b, hb, k, hk, rfl⟩ := exists_mem_upperBorelGL_mul_mem_integralGL h
  rw [map_mul,
    iwasawaCoweight_eq_of_eq_mul (glBlockSucc_mem_upperBorelGL hb) (glBlockSucc_mem_integralGL hk)
      rfl,
    iwasawaCoweight_eq_of_eq_mul hb hk rfl]
  funext i
  rw [borelDiagUnit_glBlockSucc hb]
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

end LocalFieldCoweight

/-! ### Borel Half-Modulus $\delta_B^{1/2}$, Unramified Spherical Vector, and Schwartz Indicator -/

section SphericalAndSchwartz

/-- The Weyl $2\rho$-exponent weight $i \mapsto (n - 1 - 2i) \in \mathbb{Z}$ on `Fin n` governing
the Borel modular character $\delta_{B_n}$. -/
def weylTwoRhoWeight (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (i : ℤ)

/-- Definitional formula for `weylTwoRhoWeight`. -/
theorem weylTwoRhoWeight_def (n : ℕ) (i : Fin n) :
    weylTwoRhoWeight n i = (n : ℤ) - 1 - 2 * (i : ℤ) := rfl

/-- Order-reversal antisymmetry of `weylTwoRhoWeight`: reversing `Fin n` negates the weight. -/
@[simp] theorem weylTwoRhoWeight_rev (n : ℕ) (i : Fin n) :
    weylTwoRhoWeight n i.rev = -weylTwoRhoWeight n i := by
  rw [weylTwoRhoWeight_def, weylTwoRhoWeight_def, Fin.val_rev]
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  omega

/-- The sum of `weylTwoRhoWeight n` over `Fin n` vanishes identically. -/
@[scoped simp] theorem sum_weylTwoRhoWeight (n : ℕ) : ∑ i : Fin n, weylTwoRhoWeight n i = 0 := by
  have hrev : ∑ i : Fin n, weylTwoRhoWeight n i = ∑ i : Fin n, weylTwoRhoWeight n i.rev :=
    (Equiv.Perm.sum_comp Fin.revPerm Finset.univ (weylTwoRhoWeight n) (by simp)).symm
  simp only [weylTwoRhoWeight_rev, Finset.sum_neg_distrib] at hrev
  omega

/-- Step shift of `weylTwoRhoWeight` along `Fin.castSucc : Fin m → Fin (m + 1)`. -/
theorem weylTwoRhoWeight_succ_castSucc (m : ℕ) (i : Fin m) :
    weylTwoRhoWeight (m + 1) i.castSucc = weylTwoRhoWeight m i + 1 := by
  rw [weylTwoRhoWeight_def, weylTwoRhoWeight_def, Fin.val_castSucc]
  push_cast
  ring

/-- **Mirabolic Exponent Shift Identity**: extending $\mu : \mathrm{Fin}\,m \to \mathbb{Z}$ by $0$
at the last coordinate shifts the negative Weyl pairing by $-\sum_i \mu_i$ (the exact identity
cancelling $\delta_{B_m}$ against $|\det h|^{1/2}$ in $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$
Rankin--Selberg integrals). -/
theorem neg_sum_weylTwoRhoWeight_mul_snoc_zero {m : ℕ} (μ : Fin m → ℤ) :
    -∑ i : Fin (m + 1), weylTwoRhoWeight (m + 1) i * (Fin.snoc μ 0 : Fin (m + 1) → ℤ) i =
      (-∑ i : Fin m, weylTwoRhoWeight m i * μ i) - ∑ i : Fin m, μ i := by
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero]
  have hsum :
      ∑ i : Fin m, weylTwoRhoWeight (m + 1) i.castSucc *
          (Fin.snoc μ 0 : Fin (m + 1) → ℤ) i.castSucc =
        (∑ i : Fin m, weylTwoRhoWeight m i * μ i) + ∑ i : Fin m, μ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc, weylTwoRhoWeight_succ_castSucc, add_mul, one_mul]
  rw [hsum]
  omega

/-- Algebraic Borel half-modular factor $\delta_B^{1/2}(\varpi^\mu)$ given by
`qSqrt ^ (-∑ i, weylTwoRhoWeight n i * μ i)` for a chosen square root `qSqrt : Rˣ` of $q$. -/
def borelHalfModulus {R : Type*} [CommRing R] {n : ℕ} (qSqrt : Rˣ) (μ : Fin n → ℤ) : Rˣ :=
  qSqrt ^ (-∑ i : Fin n, weylTwoRhoWeight n i * μ i)

/-- Definitional formula for `borelHalfModulus`. -/
theorem borelHalfModulus_def {R : Type*} [CommRing R] {n : ℕ} (qSqrt : Rˣ) (μ : Fin n → ℤ) :
    borelHalfModulus qSqrt μ = qSqrt ^ (-∑ i : Fin n, weylTwoRhoWeight n i * μ i) := rfl

/-- `borelHalfModulus` at the zero coweight is `1`. -/
@[simp] theorem borelHalfModulus_zero {R : Type*} [CommRing R] {n : ℕ} (qSqrt : Rˣ) :
    borelHalfModulus qSqrt (0 : Fin n → ℤ) = 1 := by simp [borelHalfModulus]

/-- `borelHalfModulus` is a homomorphism from `(Fin n → ℤ)` under addition to `Rˣ`. -/
theorem borelHalfModulus_add {R : Type*} [CommRing R] {n : ℕ} (qSqrt : Rˣ) (μ ν : Fin n → ℤ) :
    borelHalfModulus qSqrt (μ + ν) = borelHalfModulus qSqrt μ * borelHalfModulus qSqrt ν := by
  rw [borelHalfModulus_def, borelHalfModulus_def, borelHalfModulus_def, ← _root_.zpow_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  omega

/-- Central coweights `fun _ ↦ c` have trivial Borel half-modulus (`δ_B(z I_n)^{1/2} = 1`). -/
@[simp] theorem borelHalfModulus_const {R : Type*} [CommRing R] {n : ℕ} (qSqrt : Rˣ) (c : ℤ) :
    borelHalfModulus qSqrt (fun _ : Fin n ↦ c) = 1 := by
  rw [borelHalfModulus_def, ← Finset.sum_mul, sum_weylTwoRhoWeight, zero_mul, neg_zero, zpow_zero]

/-- Multiplicative mirabolic shift identity for `borelHalfModulus` on `Fin.snoc μ 0`. -/
theorem borelHalfModulus_snoc_zero {R : Type*} [CommRing R] {m : ℕ} (qSqrt : Rˣ)
    (μ : Fin m → ℤ) :
    borelHalfModulus qSqrt (Fin.snoc μ 0) =
      borelHalfModulus qSqrt μ * qSqrt ^ (-∑ i : Fin m, μ i) := by
  rw [borelHalfModulus_def, borelHalfModulus_def, neg_sum_weylTwoRhoWeight_mul_snoc_zero,
    sub_eq_add_neg, _root_.zpow_add]

section SphericalVector

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {R : Type*} [CommRing R] {n m : ℕ}

/-- **Unramified Spherical Principal-Series Vector** $\Phi_\alpha : \mathrm{GL}_n(K) \to R$ attached
to Satake parameters $\alpha : \mathrm{Fin}\,n \to R^\times$ and half-cardinality `qSqrt : Rˣ`,
normalized by $\Phi_\alpha(1) = 1$ via `iwasawaCoweight K g`. -/
noncomputable def sphericalVector (qSqrt : Rˣ) (α : Fin n → Rˣ) (g : GL (Fin n) K) : R :=
  (borelHalfModulus qSqrt (iwasawaCoweight K g) : R) *
    ∏ i : Fin n, (((α i) ^ (iwasawaCoweight K g i) : Rˣ) : R)

/-- Normalization of the unramified spherical vector at the identity element. -/
@[simp] theorem sphericalVector_one (qSqrt : Rˣ) (α : Fin n → Rˣ) :
    sphericalVector K qSqrt α (1 : GL (Fin n) K) = 1 := by
  simp [sphericalVector]

/-- Right-$\mathrm{GL}_n(\mathcal{O}_K)$ invariance of `sphericalVector`. -/
theorem sphericalVector_mul_integralGL (qSqrt : Rˣ) (α : Fin n → Rˣ) (g : GL (Fin n) K)
    {k : GL (Fin n) K} (hk : k ∈ integralGL K n) :
    sphericalVector K qSqrt α (g * k) = sphericalVector K qSqrt α g := by
  simp only [sphericalVector, iwasawaCoweight_mul_integralGL g hk]

/-- Left-$N_n(K)$ invariance of `sphericalVector` under `upperUnipotentGL K n`. -/
theorem sphericalVector_upperUnipotent_mul (qSqrt : Rˣ) (α : Fin n → Rˣ)
    {u : GL (Fin n) K} (hu : u ∈ upperUnipotentGL K n) (g : GL (Fin n) K) :
    sphericalVector K qSqrt α (u * g) = sphericalVector K qSqrt α g := by
  simp only [sphericalVector, iwasawaCoweight_upperUnipotent_mul hu g]

variable {K} in
/-- Evaluation of `sphericalVector` on the coweight torus `coweightDiag ϖ μ` for any uniformizer
`ϖ` of `K`. -/
theorem sphericalVector_coweightDiag (qSqrt : Rˣ) (α : Fin n → Rˣ) {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) (μ : Fin n → ℤ) :
    sphericalVector K qSqrt α (coweightDiag ϖ μ) =
      (borelHalfModulus qSqrt μ : R) * ∏ i : Fin n, (((α i) ^ (μ i) : Rˣ) : R) := by
  simp only [sphericalVector, iwasawaCoweight_coweightDiag hϖ μ]

variable {K} in
/-- Left-$B_n(K)$ transformation law of `sphericalVector` under `u * coweightDiag ϖ μ`. -/
theorem sphericalVector_upperUnipotent_mul_coweightDiag_mul (qSqrt : Rˣ) (α : Fin n → Rˣ)
    {u : GL (Fin n) K} (hu : u ∈ upperUnipotentGL K n) {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) (μ : Fin n → ℤ) (g : GL (Fin n) K) :
    sphericalVector K qSqrt α (u * coweightDiag ϖ μ * g) =
      (borelHalfModulus qSqrt μ : R) * (∏ i : Fin n, (((α i) ^ (μ i) : Rˣ) : R)) *
        sphericalVector K qSqrt α g := by
  rw [mul_assoc, sphericalVector_upperUnipotent_mul K qSqrt α hu]
  simp only [sphericalVector, iwasawaCoweight_coweightDiag_mul hϖ μ g, borelHalfModulus_add,
    Units.val_mul]
  have hprod : (∏ i : Fin n, (((α i) ^ ((μ + iwasawaCoweight K g) i) : Rˣ) : R)) =
      (∏ i : Fin n, (((α i) ^ (μ i) : Rˣ) : R)) *
        ∏ i : Fin n, (((α i) ^ (iwasawaCoweight K g i) : Rˣ) : R) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, _root_.zpow_add, Units.val_mul]
  rw [hprod]
  ring

/-- **Mirabolic Restriction Identity** for `sphericalVector` along `glBlockSucc`: restricting
$\Phi_\alpha$ on $\mathrm{GL}_{m+1}(K)$ to $\mathrm{diag}(h, 1)$ multiplies the $\mathrm{GL}_m$
spherical vector by $q_{\sqrt{}}^{-v_K(\det h)} = |\det h|_K^{1/2}$. -/
theorem sphericalVector_glBlockSucc (qSqrt : Rˣ) (α : Fin (m + 1) → Rˣ) (h : GL (Fin m) K) :
    sphericalVector K qSqrt α (TauCeti.glBlockSucc K m h) =
      ((qSqrt ^ (-(TauCeti.normalizedValuation K h.det).toAdd) : Rˣ) : R) *
        sphericalVector K qSqrt (fun i : Fin m ↦ α i.castSucc) h := by
  simp only [sphericalVector, iwasawaCoweight_glBlockSucc, borelHalfModulus_snoc_zero,
    sum_iwasawaCoweight_eq_det, Units.val_mul]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, zpow_zero, Units.val_one, mul_one, Fin.snoc_castSucc]
  ring

end SphericalVector

section BottomRowSchwartz

variable {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}

/-- Predicate stating that the bottom row `Fin.last n` of $g \in \mathrm{GL}_{n+1}(K)$ has all
coordinates in the valuation ring $\mathcal{O}_K$. -/
def IsIntegralBottomRow (g : GL (Fin (n + 1)) K) : Prop :=
  ∀ j : Fin (n + 1), (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j ∈ 𝒪[K]

/-- Definitional unfolding of `IsIntegralBottomRow`. -/
theorem isIntegralBottomRow_iff {g : GL (Fin (n + 1)) K} :
    IsIntegralBottomRow g ↔
      ∀ j : Fin (n + 1), (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j ∈ 𝒪[K] :=
  Iff.rfl

/-- The identity matrix has an integral bottom row. -/
@[simp] theorem isIntegralBottomRow_one : IsIntegralBottomRow (1 : GL (Fin (n + 1)) K) := by
  intro j
  rw [Units.val_one, Matrix.one_apply]
  split_ifs
  · exact 𝒪[K].one_mem
  · exact 𝒪[K].zero_mem

/-- Left-`upperUnipotentGL` invariance of `IsIntegralBottomRow`. -/
@[simp] theorem isIntegralBottomRow_upperUnipotent_mul {u : GL (Fin (n + 1)) K}
    (hu : u ∈ upperUnipotentGL K (n + 1)) (g : GL (Fin (n + 1)) K) :
    IsIntegralBottomRow (u * g) ↔ IsIntegralBottomRow g := by
  simp only [isIntegralBottomRow_iff, upperUnipotentGL_mul_apply_last hu]

/-- Right-`integralGL` invariance of `IsIntegralBottomRow`. -/
@[simp] theorem isIntegralBottomRow_mul_integralGL (g : GL (Fin (n + 1)) K) {k : GL (Fin (n + 1)) K}
    (hk : k ∈ integralGL K (n + 1)) : IsIntegralBottomRow (g * k) ↔ IsIntegralBottomRow g := by
  have hforward : ∀ (x y : GL (Fin (n + 1)) K),
      y ∈ integralGL K (n + 1) → IsIntegralBottomRow x → IsIntegralBottomRow (x * y) := by
    intro x y hy hx j
    obtain ⟨hy_int, _⟩ := mem_integralGL_iff.mp hy
    rw [Units.val_mul, Matrix.mul_apply]
    exact 𝒪[K].sum_mem fun l _ ↦ 𝒪[K].mul_mem (hx l) (hy_int l j)
  refine ⟨fun hgk ↦ ?_, hforward g k hk⟩
  simpa only [mul_inv_cancel_right] using hforward (g * k) k⁻¹ (inv_mem hk) hgk

/-- **Godement--Jacquet Bottom-Row Schwartz Indicator** on $\mathrm{GL}_{n+1}(K)$ with values in a
semiring $R$, taking $1$ if row `Fin.last n` of $g$ lies in $\mathcal{O}_K^{n+1}$ and $0$ else. -/
noncomputable def bottomRowSchwartz (R : Type*) [Semiring R] (g : GL (Fin (n + 1)) K) : R :=
  @ite R (IsIntegralBottomRow g) (Classical.propDecidable _) 1 0

/-- Evaluation of `bottomRowSchwartz` when `IsIntegralBottomRow g` holds. -/
theorem bottomRowSchwartz_eq_one_of_isIntegralBottomRow (R : Type*) [Semiring R]
    {g : GL (Fin (n + 1)) K} (hg : IsIntegralBottomRow g) : bottomRowSchwartz R g = 1 :=
  ite_eq_left hg

/-- Evaluation of `bottomRowSchwartz` when `IsIntegralBottomRow g` fails. -/
theorem bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow (R : Type*) [Semiring R]
    {g : GL (Fin (n + 1)) K} (hg : ¬IsIntegralBottomRow g) : bottomRowSchwartz R g = 0 :=
  ite_eq_right hg

/-- At the identity matrix, `bottomRowSchwartz R 1 = 1`. -/
@[simp] theorem bottomRowSchwartz_one (R : Type*) [Semiring R] :
    bottomRowSchwartz R (1 : GL (Fin (n + 1)) K) = 1 :=
  bottomRowSchwartz_eq_one_of_isIntegralBottomRow R isIntegralBottomRow_one

/-- Left-`upperUnipotentGL` invariance of `bottomRowSchwartz`. -/
@[simp] theorem bottomRowSchwartz_upperUnipotent_mul (R : Type*) [Semiring R]
    {u : GL (Fin (n + 1)) K} (hu : u ∈ upperUnipotentGL K (n + 1)) (g : GL (Fin (n + 1)) K) :
    bottomRowSchwartz R (u * g) = bottomRowSchwartz R g := by
  by_cases hg : IsIntegralBottomRow g
  · rw [bottomRowSchwartz_eq_one_of_isIntegralBottomRow R hg,
      bottomRowSchwartz_eq_one_of_isIntegralBottomRow R
        ((isIntegralBottomRow_upperUnipotent_mul hu g).mpr hg)]
  · rw [bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R hg,
      bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R
        (fun h ↦ hg ((isIntegralBottomRow_upperUnipotent_mul hu g).mp h))]

/-- Right-`integralGL` invariance of `bottomRowSchwartz`. -/
@[simp] theorem bottomRowSchwartz_mul_integralGL (R : Type*) [Semiring R]
    (g : GL (Fin (n + 1)) K) {k : GL (Fin (n + 1)) K} (hk : k ∈ integralGL K (n + 1)) :
    bottomRowSchwartz R (g * k) = bottomRowSchwartz R g := by
  by_cases hg : IsIntegralBottomRow g
  · rw [bottomRowSchwartz_eq_one_of_isIntegralBottomRow R hg,
      bottomRowSchwartz_eq_one_of_isIntegralBottomRow R
        ((isIntegralBottomRow_mul_integralGL g hk).mpr hg)]
  · rw [bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R hg,
      bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R
        (fun h ↦ hg ((isIntegralBottomRow_mul_integralGL g hk).mp h))]

section LocalFieldSchwartz

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- On a coweight diagonal element `coweightDiag ϖ μ` for a uniformizer `ϖ`, the bottom row lies in
`𝒪[K]` if and only if `0 ≤ μ (Fin.last n)`. -/
theorem isIntegralBottomRow_coweightDiag_iff {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    (μ : Fin (n + 1) → ℤ) :
    IsIntegralBottomRow (coweightDiag ϖ μ) ↔ 0 ≤ μ (Fin.last n) := by
  have hϖ1 := (TauCeti.isUniformizer_def ϖ).mp hϖ
  constructor
  · intro hg
    have hlast := hg (Fin.last n)
    rw [coweightDiag_apply, ite_eq_left rfl,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ1, toAdd_ofAdd] at hlast
    exact hlast
  · intro hμ j
    rw [coweightDiag_apply]
    split_ifs with hj
    · rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ1, toAdd_ofAdd]
      exact hμ
    · exact 𝒪[K].zero_mem

/-- **Iwasawa Characterization of Bottom-Row Integrality**: on `u * coweightDiag ϖ μ * k` with
`u ∈ N_{n+1}(K)` and `k ∈ GL_{n+1}(𝒪[K])`, row `Fin.last n` lies in `𝒪[K]` if and only if
`0 ≤ μ (Fin.last n)`. -/
theorem isIntegralBottomRow_upperUnipotent_mul_coweightDiag_mul_integralGL
    {u k : GL (Fin (n + 1)) K} (hu : u ∈ upperUnipotentGL K (n + 1))
    (hk : k ∈ integralGL K (n + 1)) {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    (μ : Fin (n + 1) → ℤ) :
    IsIntegralBottomRow (u * coweightDiag ϖ μ * k) ↔ 0 ≤ μ (Fin.last n) := by
  rw [isIntegralBottomRow_mul_integralGL _ hk, isIntegralBottomRow_upperUnipotent_mul hu,
    isIntegralBottomRow_coweightDiag_iff hϖ]

/-- Universal characterization of `IsIntegralBottomRow` on $\mathrm{GL}_{n+1}(K)$ via the last
coordinate of `iwasawaCoweight`. -/
theorem isIntegralBottomRow_iff_zero_le_iwasawaCoweight_last (g : GL (Fin (n + 1)) K) :
    IsIntegralBottomRow g ↔ 0 ≤ iwasawaCoweight K g (Fin.last n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer K
  obtain ⟨u, hu, k, hk, hfac⟩ := exists_mem_upperUnipotent_coweightDiag_mem_integralGL hϖ g
  conv_lhs => rw [hfac]
  exact isIntegralBottomRow_upperUnipotent_mul_coweightDiag_mul_integralGL hu hk hϖ _

/-- Explicit evaluation of `bottomRowSchwartz` on `u * coweightDiag ϖ μ * k`. -/
theorem bottomRowSchwartz_upperUnipotent_mul_coweightDiag_mul_integralGL
    (R : Type*) [Semiring R] {u k : GL (Fin (n + 1)) K}
    (hu : u ∈ upperUnipotentGL K (n + 1)) (hk : k ∈ integralGL K (n + 1))
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) (μ : Fin (n + 1) → ℤ) :
    bottomRowSchwartz R (u * coweightDiag ϖ μ * k) =
      if 0 ≤ μ (Fin.last n) then 1 else 0 := by
  by_cases hμ : 0 ≤ μ (Fin.last n)
  · rw [ite_eq_left hμ]
    exact bottomRowSchwartz_eq_one_of_isIntegralBottomRow R
      ((isIntegralBottomRow_upperUnipotent_mul_coweightDiag_mul_integralGL hu hk hϖ μ).mpr hμ)
  · rw [ite_eq_right hμ]
    exact bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R fun hg ↦
      hμ ((isIntegralBottomRow_upperUnipotent_mul_coweightDiag_mul_integralGL hu hk hϖ μ).mp hg)

/-- **Dominant Coweight Polynomiality Criterion for `bottomRowSchwartz`**: for a dominant coweight
`l : TauCeti.DominantWeight (n + 1)` and nontrivial semiring `R`, the Godement--Jacquet Schwartz
indicator on `u * coweightDiag ϖ l.1 * k` equals `1` if and only if `l.IsPolynomial`
(`∀ i, 0 ≤ l.1 i`). -/
theorem bottomRowSchwartz_dominantWeight_eq_one_iff (R : Type*) [Semiring R] [Nontrivial R]
    {u k : GL (Fin (n + 1)) K} (hu : u ∈ upperUnipotentGL K (n + 1))
    (hk : k ∈ integralGL K (n + 1)) {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ)
    (l : TauCeti.DominantWeight (n + 1)) :
    bottomRowSchwartz R (u * coweightDiag ϖ l.1 * k) = 1 ↔ l.IsPolynomial := by
  rw [bottomRowSchwartz_upperUnipotent_mul_coweightDiag_mul_integralGL R hu hk hϖ l.1,
    TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift,
    TauCeti.DominantWeight.detShift_succ]
  split_ifs with hlast
  · exact ⟨fun _ ↦ hlast, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ False.elim (zero_ne_one h01), fun hl ↦ False.elim (hlast hl)⟩

end LocalFieldSchwartz

end BottomRowSchwartz

end SphericalAndSchwartz

/-! ### Concrete $\mathbb{Q}_p$ (`ℚ_[p]`) Non-Vacuity Witnesses & Sharpness Counterexamples -/

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- The canonical uniformizer $p \in \mathbb{Q}_p^\times$ of the $p$-adic field `ℚ_[p]`. -/
noncomputable def padicUniformizer : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Underlying `ℚ_[p]` value of `padicUniformizer p`. -/
@[scoped simp] theorem coe_padicUniformizer :
    ((padicUniformizer p : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p]) := rfl

/-- `padicUniformizer p` is a uniformizer of `ℚ_[p]`. -/
theorem isUniformizer_padicUniformizer : TauCeti.IsUniformizer ℚ_[p] (padicUniformizer p) :=
  TauCeti.Padic.isUniformizer_natCast_self p

/-- Additive normalized valuation of `padicUniformizer p` equals `1`. -/
theorem toAdd_normalizedValuation_padicUniformizer :
    (TauCeti.normalizedValuation ℚ_[p] (padicUniformizer p)).toAdd = 1 := by
  rw [(TauCeti.isUniformizer_def (padicUniformizer p)).mp (isUniformizer_padicUniformizer p),
    toAdd_ofAdd]

/-- Explicit non-upper-triangular lower-unipotent matrix
$\begin{psmallmatrix} 1 & 0 \\ p^{-1} & 1 \end{psmallmatrix} \in \mathrm{GL}_2(\mathbb{Q}_p)$
realizing the nontrivial Bruhat cell of $\mathrm{GL}_2(\mathbb{Q}_p)$. -/
noncomputable def padicLowerUnipotentTwo : GL (Fin 2) ℚ_[p] :=
  TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (((padicUniformizer p)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])

/-- Diagonal entries of `padicLowerUnipotentTwo p` are both equal to `1`. -/
@[scoped simp] theorem padicLowerUnipotentTwo_diag (i : Fin 2) :
    (padicLowerUnipotentTwo p : Matrix (Fin 2) (Fin 2) ℚ_[p]) i i = 1 := by
  revert i
  refine forall_fin_two ?_ ?_
  · simp [padicLowerUnipotentTwo, Matrix.transvection]
  · simp [padicLowerUnipotentTwo, Matrix.transvection]

/-- Lower-left `(1, 0)` entry of `padicLowerUnipotentTwo p` is `p⁻¹`. -/
@[scoped simp] theorem padicLowerUnipotentTwo_one_zero :
    (padicLowerUnipotentTwo p : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = (p : ℚ_[p])⁻¹ := by
  simp [padicLowerUnipotentTwo, Matrix.transvection]

/-- `padicLowerUnipotentTwo p` does not belong to `upperBorelGL ℚ_[p] 2`. -/
theorem padicLowerUnipotentTwo_notMem_upperBorelGL :
    padicLowerUnipotentTwo p ∉ upperBorelGL ℚ_[p] 2 := by
  intro hb
  have h10 := hb (show (0 : Fin 2) < 1 by decide)
  rw [padicLowerUnipotentTwo_one_zero] at h10
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h10

/-- Explicit Iwasawa coweight of $\begin{psmallmatrix} 1 & 0 \\ p^{-1} & 1 \end{psmallmatrix}$ in
$\mathrm{GL}_2(\mathbb{Q}_p) = B_2(\mathbb{Q}_p) \cdot \mathrm{GL}_2(\mathbb{Z}_p)$: since
$\begin{psmallmatrix} 1 & 0 \\ p^{-1} & 1 \end{psmallmatrix} =
\begin{psmallmatrix} p & 1 \\ 0 & p^{-1} \end{psmallmatrix}
\begin{psmallmatrix} 0 & -1 \\ 1 & p \end{psmallmatrix}$, its Iwasawa coweight is `(1, -1)`. -/
@[simp] theorem iwasawaCoweight_padicLowerUnipotentTwo :
    iwasawaCoweight ℚ_[p] (padicLowerUnipotentTwo p) = ![1, -1] := by
  let b : GL (Fin 2) ℚ_[p] :=
    TauCeti.GL2Borel.mk (padicUniformizer p) (padicUniformizer p)⁻¹ 1
  have hb : b ∈ upperBorelGL ℚ_[p] 2 := by
    rw [mem_upperBorelGL_iff]
    refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    · exact fun h ↦ False.elim (lt_irrefl 0 h)
    · exact fun h ↦ False.elim (Nat.not_lt_zero 1 h)
    · exact fun _ ↦ by simp [b]
    · exact fun h ↦ False.elim (lt_irrefl 1 h)
  let k₀ : GL (Fin 2) 𝒪[ℚ_[p]] :=
    { val := Matrix.of ![![(0 : 𝒪[ℚ_[p]]), -1], ![1, (p : 𝒪[ℚ_[p]])]]
      inv := Matrix.of ![![(p : 𝒪[ℚ_[p]]), 1], ![-1, 0]]
      val_inv := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        revert j
        revert i
        refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
        · simp
        · simp
        · simp
        · simp
      inv_val := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        revert j
        revert i
        refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
        · simp
        · simp
        · simp
        · simp }
  let k : GL (Fin 2) ℚ_[p] := Matrix.GeneralLinearGroup.map 𝒪[ℚ_[p]].subtype k₀
  have hk : k ∈ integralGL ℚ_[p] 2 := ⟨k₀, rfl⟩
  have hpinv : (p : ℚ_[p])⁻¹ * (p : ℚ_[p]) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hbk : padicLowerUnipotentTwo p = b * k := by
    apply Units.ext
    ext i j
    rw [Units.val_mul, TauCeti.GL2Borel.coe_mk, Matrix.mul_apply, Fin.sum_univ_two]
    revert j
    revert i
    refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    · simp [padicLowerUnipotentTwo, k, k₀, Matrix.transvection]
    · simp [padicLowerUnipotentTwo, k, k₀, Matrix.transvection]
    · simp [padicLowerUnipotentTwo, k, k₀, Matrix.transvection]
    · simp [padicLowerUnipotentTwo, k, k₀, Matrix.transvection, hpinv]
  rw [iwasawaCoweight_eq_of_eq_mul hb hk hbk]
  funext i
  revert i
  refine forall_fin_two ?_ ?_
  · have hb0 : borelDiagUnit ⟨b, hb⟩ 0 = padicUniformizer p := Units.ext (by simp [b])
    rw [hb0, toAdd_normalizedValuation_padicUniformizer]
    rfl
  · have hb1 : borelDiagUnit ⟨b, hb⟩ 1 = (padicUniformizer p)⁻¹ := Units.ext (by simp [b])
    rw [hb1, map_inv, toAdd_inv, toAdd_normalizedValuation_padicUniformizer]
    rfl

/-- **Sharpness Witness**: outside `upperBorelGL ℚ_[p] 2`, `iwasawaCoweight` is NOT given by the
valuations of the matrix's diagonal entries (`![1, -1] ≠ ![0, 0]`, even though both diagonal
entries of `padicLowerUnipotentTwo p` equal `1`). -/
theorem iwasawaCoweight_padicLowerUnipotentTwo_ne_zero :
    iwasawaCoweight ℚ_[p] (padicLowerUnipotentTwo p) ≠ 0 := by
  intro h0
  have h := congrFun (iwasawaCoweight_padicLowerUnipotentTwo p |>.symm.trans h0) 0
  simp at h

/-- **Sharpness Witness for `bottomRowSchwartz`**: `bottomRowSchwartz` vanishes on
`padicLowerUnipotentTwo p` because its bottom Iwasawa coweight exponent is `-1 < 0`. -/
@[simp]
theorem bottomRowSchwartz_padicLowerUnipotentTwo (R : Type*) [Semiring R] :
    bottomRowSchwartz R (padicLowerUnipotentTwo p) = 0 := by
  refine bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R ?_
  rw [isIntegralBottomRow_iff_zero_le_iwasawaCoweight_last,
    iwasawaCoweight_padicLowerUnipotentTwo]
  decide

/-- Explicit evaluation of `sphericalVector` on `padicLowerUnipotentTwo p` in `GL (Fin 2) ℚ_[p]`. -/
theorem sphericalVector_padicLowerUnipotentTwo {R : Type*} [CommRing R]
    (qSqrt : Rˣ) (α : Fin 2 → Rˣ) :
    sphericalVector ℚ_[p] qSqrt α (padicLowerUnipotentTwo p) =
      ((qSqrt ^ (-2 : ℤ) : Rˣ) : R) * ((α 0 : R) * (((α 1)⁻¹ : Rˣ) : R)) := by
  simp only [sphericalVector, iwasawaCoweight_padicLowerUnipotentTwo, borelHalfModulus_def,
    Fin.sum_univ_two, Fin.prod_univ_two, weylTwoRhoWeight_def]
  norm_num

/-- Rank-$3$ mirabolic witness in `GL (Fin 3) ℚ_[p]`: embedding `padicLowerUnipotentTwo p` via
`glBlockSucc` produces Iwasawa coweight `![1, -1, 0]`. -/
theorem iwasawaCoweight_glBlockSucc_padicLowerUnipotentTwo :
    iwasawaCoweight ℚ_[p] (TauCeti.glBlockSucc ℚ_[p] 2 (padicLowerUnipotentTwo p)) =
      ![1, -1, 0] := by
  rw [iwasawaCoweight_glBlockSucc, iwasawaCoweight_padicLowerUnipotentTwo]
  funext i
  revert i
  refine forall_fin_three ?_ ?_ ?_
  · rfl
  · rfl
  · rfl

/-- Rank-$3$ Schwartz non-vanishing on `glBlockSucc ℚ_[p] 2 (padicLowerUnipotentTwo p)`:
because the third coordinate of `![1, -1, 0]` is `0 ≥ 0`, `bottomRowSchwartz` evaluates to `1`
even though the embedded $2 \times 2$ block has non-integral entries! -/
@[simp]
theorem bottomRowSchwartz_glBlockSucc_padicLowerUnipotentTwo (R : Type*) [Semiring R] :
    bottomRowSchwartz R (TauCeti.glBlockSucc ℚ_[p] 2 (padicLowerUnipotentTwo p)) = 1 := by
  refine bottomRowSchwartz_eq_one_of_isIntegralBottomRow R ?_
  rw [isIntegralBottomRow_iff_zero_le_iwasawaCoweight_last,
    iwasawaCoweight_glBlockSucc_padicLowerUnipotentTwo]
  decide

/-- Rank-$3$ explicit evaluation of `sphericalVector` and `bottomRowSchwartz` on a dominant
non-polynomial coweight `![3, 1, -2]` in `GL (Fin 3) ℚ_[p]`. -/
theorem padicFinThree_coweightDiag_eval {R : Type*} [CommRing R] (qSqrt : Rˣ)
    (α : Fin 3 → Rˣ) :
    sphericalVector ℚ_[p] qSqrt α (coweightDiag (padicUniformizer p) ![3, 1, -2]) =
        ((qSqrt ^ (-10 : ℤ) : Rˣ) : R) *
          ((((α 0) ^ (3 : ℤ) : Rˣ) : R) * (α 1 : R) * (((α 2) ^ (-2 : ℤ) : Rˣ) : R)) ∧
      bottomRowSchwartz R (coweightDiag (padicUniformizer p) ![3, 1, -2]) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [sphericalVector_coweightDiag qSqrt α (isUniformizer_padicUniformizer p) ![3, 1, -2],
      borelHalfModulus_def, Fin.sum_univ_three, Fin.prod_univ_three]
    simp only [weylTwoRhoWeight_def]
    norm_num
  · refine bottomRowSchwartz_eq_zero_of_not_isIntegralBottomRow R ?_
    rw [isIntegralBottomRow_coweightDiag_iff (isUniformizer_padicUniformizer p)]
    decide

end PadicWitnesses

end Automorphic.PadicIwasawa
