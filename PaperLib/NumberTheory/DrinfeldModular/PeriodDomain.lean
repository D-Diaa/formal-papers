module

public import PaperLib.FieldTheory.RatFunc.InftyComplex
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Cardinality
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Drinfeld Period Spaces $\Psi^r$, $\Omega^r$, Successive Minimal Bases, and Fundamental Domains

Over a finite field $F$ ($A = F[X]$, $K_\infty = \mathrm{RatFunc.InftyField}\,F$,
$C_\infty = \mathrm{RatFunc.InftyComplex}\,F$), this module develops $K_\infty$-orthogonality,
the Drinfeld symmetric spaces $\Psi^r$ and $\Omega^r$ with $\mathrm{GL}_r(K_\infty)$- and
$\mathrm{GL}_r(F[X])$-actions, discrete $A$-lattices, successive minimal bases (SMBs), the
Bruhat–Tits norm, the fundamental domain $\mathbf{F}^r$, distinguished subdomains
$\mathbf{F}_{\mathbf{k}}^r$, and boundary norm estimates on $\mathbf{F}^r$.

## Main declarations

* `IsKInftyOrthogonal`, `DrinfeldPsi`, `DrinfeldOmega`, `tailOmega`, `autFactor`, `actPsi`,
  `actOmega`, `glAToKInfty`, `autFactor_mul`, `periodLattice_actOmega`.
* `periodLattice`, `IsALattice`, `isALattice_iff_exists_drinfeldPsi`, `IsSMB`, `exists_isSMB`,
  `IsSMB.norm_eq_of_isSMB`.
* `FundamentalDomain`, `IsFundamentalIndex`, `DistinguishedDomain`, `btNorm`,
  `exists_mem_fundamentalDomain`, `finite_glA_orbit_inter_fundamentalDomain`,
  `norm_one_sub_first_div_mem_periodLattice_tailOmega`,
  `witness_distinguishedDomain_zmod2`, `witness_not_isKInftyOrthogonal_zmod2`.
-/

@[expose] public section

noncomputable section

open Polynomial RatFunc Matrix
open scoped Polynomial NNReal

namespace DrinfeldModular

/-! ### 1. $K_\infty$-Orthogonality in $C_\infty$ -/

section KInftyOrthogonal

variable {F : Type*} [Field F] [Finite F]

/-- A finite family `v : ι → InftyComplex F` is $K_\infty$-orthogonal if the norm of every
$K_\infty$-linear combination equals the maximum of the norms of its summands. -/
def IsKInftyOrthogonal {ι : Type*} [Fintype ι] (v : ι → InftyComplex F) : Prop :=
  ∀ a : ι → InftyField F,
    ‖∑ i, a i • v i‖ = ((Finset.univ.sup fun i ↦ ‖a i • v i‖₊ : ℝ≥0) : ℝ)

/-- Explicit definitional unfolding of `DrinfeldModular.IsKInftyOrthogonal`. -/
theorem isKInftyOrthogonal_def {ι : Type*} [Fintype ι] (v : ι → InftyComplex F) :
    IsKInftyOrthogonal v ↔
      ∀ a : ι → InftyField F,
        ‖∑ i, a i • v i‖ = ((Finset.univ.sup fun i ↦ ‖a i • v i‖₊ : ℝ≥0) : ℝ) := Iff.rfl

private lemma norm_smul_K (c : InftyField F) (z : InftyComplex F) : ‖c • z‖ = ‖c‖ * ‖z‖ := by
  rw [Algebra.smul_def, norm_mul, InftyComplex.norm_algebraMap_inftyField]

private lemma nnnorm_smul_K (c : InftyField F) (z : InftyComplex F) : ‖c • z‖₊ = ‖c‖₊ * ‖z‖₊ :=
  Subtype.ext (norm_smul_K c z)

private lemma poly_smul_eq (p : F[X]) (z : InftyComplex F) :
    p • z = (algebraMap F[X] (InftyField F) p) • z := by
  rw [Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply F[X] (InftyField F) (InftyComplex F)]

private lemma sum_poly_smul_eq {ι : Type*} (s : Finset ι) (a : ι → F[X]) (v : ι → InftyComplex F) :
    (∑ i ∈ s, a i • v i) = ∑ i ∈ s, (algebraMap F[X] (InftyField F) (a i)) • v i :=
  Finset.sum_congr rfl fun i _ ↦ poly_smul_eq (a i) (v i)

private lemma mem_span_K_of_mem_span_poly {s : Set (InftyComplex F)} {x : InftyComplex F}
    (hx : x ∈ Submodule.span F[X] s) : x ∈ Submodule.span (InftyField F) s :=
  (Submodule.span_le.mpr fun _ hy ↦ Submodule.subset_span hy :
    Submodule.span F[X] s ≤ (Submodule.span (InftyField F) s).restrictScalars F[X]) hx

private lemma one_le_norm_poly {p : F[X]} (hp : p ≠ 0) :
    1 ≤ ‖algebraMap F[X] (InftyField F) p‖ :=
  (InftyField.norm_polynomial F hp) ▸
    one_le_pow₀ (by exact_mod_cast (Finite.one_lt_card (α := F)).le)

private lemma norm_add_eq_left_of_lt {E : Type*} [SeminormedAddCommGroup E]
    (hna : IsNonarchimedean (norm : E → ℝ)) {x y : E} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  have hge := hna (x + y) (-y); rw [add_neg_cancel_right, norm_neg] at hge
  exact le_antisymm ((hna x y).trans (max_le le_rfl h.le))
    ((le_max_iff.mp hge).resolve_right (not_le_of_gt h))

private lemma norm_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → InftyComplex F) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (InftyComplex.isNonarchimedean F _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_sum_lt_of_forall {ι : Type*} (s : Finset ι) (f : ι → InftyComplex F) {B : ℝ}
    (hB : 0 < B) (hf : ∀ i ∈ s, ‖f i‖ < B) : ‖∑ i ∈ s, f i‖ < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (InftyComplex.isNonarchimedean F _ _).trans_lt (max_lt
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Equivalent `algebraMap`-multiplication characterization of `IsKInftyOrthogonal`. -/
theorem isKInftyOrthogonal_iff_mul {ι : Type*} [Fintype ι] (v : ι → InftyComplex F) :
    IsKInftyOrthogonal v ↔
      ∀ a : ι → InftyField F,
        ‖∑ i, algebraMap (InftyField F) (InftyComplex F) (a i) * v i‖ =
          ((Finset.univ.sup fun i ↦ ‖a i‖₊ * ‖v i‖₊ : ℝ≥0) : ℝ) :=
  forall_congr' fun a ↦ by
    rw [show (∑ i, a i • v i) = ∑ i, algebraMap (InftyField F) (InftyComplex F) (a i) * v i from
          Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def (a i) (v i),
        show (fun i ↦ ‖a i • v i‖₊) = fun i ↦ ‖a i‖₊ * ‖v i‖₊ from
          funext fun i ↦ nnnorm_smul_K (a i) (v i)]

/-- For a $K_\infty$-orthogonal family, each summand norm is bounded by the total norm. -/
theorem IsKInftyOrthogonal.norm_smul_le {ι : Type*} [Fintype ι] {v : ι → InftyComplex F}
    (hv : IsKInftyOrthogonal v) (a : ι → InftyField F) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ ‖∑ j, a j • v j‖ := by
  rw [hv a, ← norm_smul_K]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖a j • v j‖₊) (Finset.mem_univ i))

/-- Nonempty `Finset.sup'` form of `IsKInftyOrthogonal`. -/
theorem IsKInftyOrthogonal.norm_sum_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ι → InftyComplex F} (hv : IsKInftyOrthogonal v) (a : ι → InftyField F) :
    ‖∑ i, a i • v i‖ = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖a i‖ * ‖v i‖ := by
  rw [hv a, ← Finset.sup'_eq_sup Finset.univ_nonempty,
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (g := ((↑) : ℝ≥0 → ℝ)) NNReal.coe_max]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ norm_smul_K (a i) (v i)

/-- A $K_\infty$-orthogonal family of nonzero vectors is $K_\infty$-linearly independent. -/
theorem IsKInftyOrthogonal.linearIndependent {ι : Type*} [Fintype ι] {v : ι → InftyComplex F}
    (hv : IsKInftyOrthogonal v) (hne : ∀ i, v i ≠ 0) :
    LinearIndependent (InftyField F) v := Fintype.linearIndependent_iff.mpr fun a ha i ↦
  norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left
    (by simpa [ha] using hv.norm_smul_le a i) (norm_pos_iff.mpr (hne i))) (norm_nonneg _))

/-- Composing a $K_\infty$-orthogonal family with an injective map preserves orthogonality. -/
theorem IsKInftyOrthogonal.comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → InftyComplex F} (hv : IsKInftyOrthogonal v) {f : κ → ι} (hf : Function.Injective f) :
    IsKInftyOrthogonal (v ∘ f) := fun a ↦ by
  classical
  let b : ι → InftyField F := fun i ↦ if h : ∃ k, f k = i then a h.choose else 0
  have hb : ∀ k, b (f k) = a k := fun k ↦ by
    have h : ∃ k', f k' = f k := ⟨k, rfl⟩
    simp only [b, h, ↓reduceDIte]; exact congrArg a (hf h.choose_spec)
  rw [show (∑ k, a k • (v ∘ f) k) = ∑ i, b i • v i by
      symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
        Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [hb]
      · exact fun i _ hi ↦ by simp [b, show ¬ ∃ k, f k = i from fun ⟨k, hk⟩ ↦
          hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)],
    hv b, show (Finset.univ.sup fun i ↦ ‖b i • v i‖₊) =
        Finset.univ.sup fun k ↦ ‖a k • (v ∘ f) k‖₊ from le_antisymm
      (Finset.sup_le fun i _ ↦ by
        by_cases hi : ∃ k, f k = i
        · obtain ⟨k, rfl⟩ := hi; rw [hb]
          exact Finset.le_sup (f := fun k ↦ ‖a k • (v ∘ f) k‖₊) (Finset.mem_univ k)
        · simp [b, hi])
      (Finset.sup_le fun k _ ↦ by
        simpa [hb] using Finset.le_sup (f := fun i ↦ ‖b i • v i‖₊) (Finset.mem_univ (f k)))]

/-- Reindexing a $K_\infty$-orthogonal family by an equivalence preserves orthogonality. -/
theorem IsKInftyOrthogonal.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → InftyComplex F} (hv : IsKInftyOrthogonal v) (e : κ ≃ ι) :
    IsKInftyOrthogonal (v ∘ e) := hv.comp_injective e.injective

/-- Scaling a $K_\infty$-orthogonal family by a scalar in $C_\infty$ preserves orthogonality. -/
theorem IsKInftyOrthogonal.mul_const {ι : Type*} [Fintype ι] {v : ι → InftyComplex F}
    (hv : IsKInftyOrthogonal v) {c : InftyComplex F} :
    IsKInftyOrthogonal (fun i ↦ c * v i) := fun a ↦ by
  rw [show (∑ i, a i • (c * v i)) = c * ∑ i, a i • v i by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Algebra.smul_def]; ring,
    norm_mul, hv a, show (Finset.univ.sup fun i ↦ ‖a i • (c * v i)‖₊) =
        ‖c‖₊ * Finset.univ.sup fun i ↦ ‖a i • v i‖₊ by
      rw [show (fun i ↦ ‖a i • (c * v i)‖₊) = fun i ↦ ‖c‖₊ * ‖a i • v i‖₊ from
        funext fun i ↦ by rw [nnnorm_smul_K, nnnorm_smul_K, nnNorm_mul, mul_left_comm]]
      refine le_antisymm (Finset.sup_le fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := fun j ↦ ‖a j • v j‖₊) (Finset.mem_univ i)) (NNReal.coe_nonneg _)) ?_
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ ‖a j • v j‖₊)
        rw [hi]; exact Finset.le_sup (f := fun j ↦ ‖c‖₊ * ‖a j • v j‖₊) (Finset.mem_univ i)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp,
    NNReal.coe_mul, coe_nnNorm]

/-- Norm formula for $F[X]$-linear combinations of a $K_\infty$-orthogonal family. -/
theorem IsKInftyOrthogonal.norm_poly_sum {ι : Type*} [Fintype ι] {v : ι → InftyComplex F}
    (hv : IsKInftyOrthogonal v) (a : ι → F[X]) :
    ‖∑ i, algebraMap F[X] (InftyComplex F) (a i) * v i‖ =
      ((Finset.univ.sup fun i ↦ ‖algebraMap F[X] (InftyField F) (a i)‖₊ * ‖v i‖₊ : ℝ≥0) : ℝ) := by
  simpa [IsScalarTower.algebraMap_apply F[X] (InftyField F) (InftyComplex F)] using
    (isKInftyOrthogonal_iff_mul v).mp hv (fun i ↦ algebraMap F[X] (InftyField F) (a i))

private lemma finite_poly_norm_le (R : ℝ) :
    {p : F[X] | ‖algebraMap F[X] (InftyField F) p‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hfin : ({p : F[X] | p.degree < (N + 1 : ℕ)}).Finite := Set.finite_coe_iff.mp <|
    Finite.of_injective (fun (p : {p : F[X] | p.degree < (N + 1 : ℕ)}) (i : Fin (N + 1)) ↦
      p.1.coeff i.1) fun ⟨p, hp⟩ ⟨q, hq⟩ h ↦ Subtype.ext <| by
    ext n
    exact if hn : n < N + 1 then congrFun h ⟨n, hn⟩ else by
      have hle : (N + 1 : WithBot ℕ) ≤ (n : WithBot ℕ) := WithBot.coe_le_coe.mpr (not_lt.mp hn)
      rw [Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le hle),
        Polynomial.coeff_eq_zero_of_degree_lt (hq.trans_le hle)]
  refine hfin.subset fun p hp ↦ ?_
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [Set.mem_ofPred_eq, InftyField.norm_polynomial F hp0] at hp
    simp only [Set.mem_ofPred_eq, Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]
    have hnat : p.natDegree < N := Nat.cast_lt.mp <|
      ((by exact_mod_cast Nat.lt_two_pow_self : (p.natDegree : ℝ) < (2 : ℝ) ^ p.natDegree).trans_le
        (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (Finite.one_lt_card (α := F))) _)).trans
        (hp.trans_lt hN)
    omega

/-- The $F[X]$-span of a $K_\infty$-orthogonal family of nonzero vectors is discrete. -/
theorem IsKInftyOrthogonal.finite_span_norm_le {ι : Type*} [Fintype ι] {v : ι → InftyComplex F}
    (hv : IsKInftyOrthogonal v) (hne : ∀ i, v i ≠ 0) (R : ℝ) :
    {x ∈ Submodule.span F[X] (Set.range v) | ‖x‖ ≤ R}.Finite := by
  refine ((Set.Finite.pi fun i ↦ finite_poly_norm_le (R / ‖v i‖)).image
      (fun a : ι → F[X] ↦ ∑ i, a i • v i)).subset fun x ⟨hx_span, hx_norm⟩ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_span; obtain ⟨a, rfl⟩ := hx_span
  refine ⟨a, fun i _ ↦ ?_, rfl⟩
  rw [Set.mem_ofPred_eq, le_div_iff₀ (norm_pos_iff.mpr (hne i))]
  exact (sum_poly_smul_eq Finset.univ a v ▸
    hv.norm_smul_le (fun j ↦ algebraMap F[X] (InftyField F) (a j)) i).trans hx_norm

end KInftyOrthogonal

/-! ### 2. Drinfeld Period Spaces $\Psi^r$ and $\Omega^r$ and $\mathrm{GL}_r(K_\infty)$-Action -/

section PeriodSpaces

variable (F : Type*) [Field F] [Finite F]

/-- The last coordinate index $r - 1$ in `Fin r` when $0 < r$. -/
def lastIdx {r : ℕ} (hr : 0 < r) : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩

/-- The first coordinate index $0$ in `Fin r` when $0 < r$. -/
def firstIdx {r : ℕ} (hr : 0 < r) : Fin r := ⟨0, hr⟩

/-- Drop the first coordinate of a tuple `ω : Fin r → α`, producing a tuple on `Fin (r - 1)`. -/
def tailVec {α : Type*} {r : ℕ} (ω : Fin r → α) : Fin (r - 1) → α :=
  fun i ↦ ω ⟨i.1 + 1, by omega⟩

@[simp, grind =]
theorem tailVec_apply {α : Type*} {r : ℕ} (ω : Fin r → α) (i : Fin (r - 1)) :
    tailVec ω i = ω ⟨i.1 + 1, by omega⟩ := rfl

/-- The Drinfeld period space $\Psi^r$ of $K_\infty$-linearly independent $r$-tuples
in $C_\infty$. -/
abbrev DrinfeldPsi (r : ℕ) :=
  {ω : Fin r → InftyComplex F // LinearIndependent (InftyField F) ω}

/-- The normalized Drinfeld upper half-space $\Omega^r$: $K_\infty$-linearly independent $r$-tuples
in $C_\infty$ with last entry $1$ (for $r > 0$). -/
abbrev DrinfeldOmega (r : ℕ) :=
  {ω : Fin r → InftyComplex F //
    LinearIndependent (InftyField F) ω ∧ ∀ hr : 0 < r, ω (lastIdx hr) = 1}

/-- Canonical group homomorphism embedding $\mathrm{GL}_r(F[X])$ into $\mathrm{GL}_r(K_\infty)$. -/
def glAToKInfty (r : ℕ) : GL (Fin r) F[X] →* GL (Fin r) (InftyField F) :=
  Matrix.GeneralLinearGroup.map (algebraMap F[X] (InftyField F))

variable {F}

@[simp, grind =]
theorem glAToKInfty_apply {r : ℕ} (γ : GL (Fin r) F[X]) (i j : Fin r) :
    (glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)) i j =
      algebraMap F[X] (InftyField F) ((γ : Matrix (Fin r) (Fin r) F[X]) i j) := rfl

/-- Injectivity of the index shift `i ↦ i + 1` from `Fin (r - 1)` into `Fin r`. -/
theorem tailIdx_injective (r : ℕ) :
    Function.Injective (fun i : Fin (r - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin r)) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Every entry of `ω : DrinfeldPsi F r` is nonzero. -/
theorem DrinfeldPsi.entry_ne_zero {r : ℕ} (ω : DrinfeldPsi F r) (i : Fin r) : ω.1 i ≠ 0 :=
  ω.2.ne_zero i

/-- Every entry of `ω : DrinfeldOmega F r` is nonzero. -/
theorem DrinfeldOmega.entry_ne_zero {r : ℕ} (ω : DrinfeldOmega F r) (i : Fin r) : ω.1 i ≠ 0 :=
  ω.2.1.ne_zero i

@[simp, grind =]
theorem DrinfeldOmega.last_eq_one {r : ℕ} (ω : DrinfeldOmega F r) (hr : 0 < r) :
    ω.1 (lastIdx hr) = 1 := ω.2.2 hr

/-- View a normalized period tuple `ω : DrinfeldOmega F r` as an element of `DrinfeldPsi F r`. -/
def DrinfeldOmega.toPsi {r : ℕ} (ω : DrinfeldOmega F r) : DrinfeldPsi F r := ⟨ω.1, ω.2.1⟩

@[simp, grind =]
theorem DrinfeldOmega.toPsi_val {r : ℕ} (ω : DrinfeldOmega F r) : ω.toPsi.1 = ω.1 := rfl

/-- Normalize `ω : DrinfeldPsi F r` to `DrinfeldOmega F r` by dividing by its last entry. -/
def DrinfeldPsi.toOmega {r : ℕ} (ω : DrinfeldPsi F r) : DrinfeldOmega F r :=
  if hr : 0 < r then
    ⟨fun i ↦ (ω.1 (lastIdx hr))⁻¹ * ω.1 i,
      Fintype.linearIndependent_iff.mpr fun a ha ↦ Fintype.linearIndependent_iff.mp ω.2 a
        ((mul_eq_zero.mp (show (ω.1 (lastIdx hr))⁻¹ * ∑ i, a i • ω.1 i = 0 by
          rw [Finset.mul_sum]; convert ha using 2 with i
          simp only [Algebra.smul_def]; ring)).resolve_left
          (inv_ne_zero (ω.entry_ne_zero (lastIdx hr)))),
      fun _ ↦ inv_mul_cancel₀ (ω.entry_ne_zero (lastIdx hr))⟩
  else ⟨ω.1, ω.2, fun h ↦ (hr h).elim⟩

@[simp, grind =]
theorem DrinfeldPsi.toOmega_val_of_pos {r : ℕ} (ω : DrinfeldPsi F r) (hr : 0 < r) (i : Fin r) :
    ω.toOmega.1 i = (ω.1 (lastIdx hr))⁻¹ * ω.1 i := by simp [DrinfeldPsi.toOmega, hr]

/-- Project $\Omega^r \to \Omega^{r - 1}$ by dropping the first coordinate $\omega_0$. -/
def tailOmega {r : ℕ} (ω : DrinfeldOmega F r) : DrinfeldOmega F (r - 1) :=
  ⟨tailVec ω.1, ω.2.1.comp _ (tailIdx_injective r), fun hr' ↦ by
    have hr : 0 < r := by omega
    have hidx : (⟨(lastIdx hr').1 + 1, by omega⟩ : Fin r) = lastIdx hr :=
      Fin.ext (by simp only [lastIdx]; omega)
    simp only [tailVec, hidx, ω.last_eq_one hr]⟩

@[simp, grind =]
theorem tailOmega_val {r : ℕ} (ω : DrinfeldOmega F r) (i : Fin (r - 1)) :
    (tailOmega ω).1 i = ω.1 ⟨i.1 + 1, by omega⟩ := rfl

/-- Automorphy factor $\mathrm{aut}(\gamma, \omega) = \sum_j \gamma_{r-1, j} \omega_j$
($1$ if $r = 0$). -/
def autFactor {r : ℕ} (γ : Matrix (Fin r) (Fin r) (InftyField F))
    (ω : Fin r → InftyComplex F) : InftyComplex F :=
  if hr : 0 < r then
    ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F) (γ (lastIdx hr) j) * ω j
  else 1

/-- Explicit definitional unfolding of `DrinfeldModular.autFactor`. -/
theorem autFactor_def {r : ℕ} (γ : Matrix (Fin r) (Fin r) (InftyField F))
    (ω : Fin r → InftyComplex F) :
    autFactor γ ω =
      if hr : 0 < r then
        ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F) (γ (lastIdx hr) j) * ω j
      else 1 := rfl

@[simp, grind =]
theorem autFactor_of_pos {r : ℕ} (hr : 0 < r) (γ : Matrix (Fin r) (Fin r) (InftyField F))
    (ω : Fin r → InftyComplex F) :
    autFactor γ ω =
      ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F) (γ (lastIdx hr) j) * ω j := by
  simp [autFactor, hr]

private lemma mulVec_map_apply {r : ℕ} (γ : Matrix (Fin r) (Fin r) (InftyField F))
    (ω : Fin r → InftyComplex F) (i : Fin r) :
    (γ.map (algebraMap (InftyField F) (InftyComplex F))).mulVec ω i =
      ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F) (γ i j) * ω j := by
  simp [Matrix.mulVec, dotProduct]

/-- Left multiplication by $\gamma \in \mathrm{GL}_r(K_\infty)$ preserves $K_\infty$-linear
independence. -/
theorem linearIndependent_mulVec_gl {r : ℕ} (γ : GL (Fin r) (InftyField F))
    {ω : Fin r → InftyComplex F} (hω : LinearIndependent (InftyField F) ω) :
    LinearIndependent (InftyField F)
      (((γ : Matrix (Fin r) (Fin r) (InftyField F)).map
        (algebraMap (InftyField F) (InftyComplex F))).mulVec ω) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  let M : Matrix (Fin r) (Fin r) (InftyField F) := γ
  have hvec : vecMul a M = 0 := funext fun j ↦
    Fintype.linearIndependent_iff.mp hω (vecMul a M) (by
      rw [show (∑ j, vecMul a M j • ω j) =
          ∑ i, a i • ((M.map (algebraMap (InftyField F) (InftyComplex F))).mulVec ω i) by
        simp_rw [Matrix.vecMul, dotProduct, mulVec_map_apply, Algebra.smul_def, map_sum, map_mul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm, ha]) j
  exact congrFun (by rw [← Matrix.vecMul_one a, ← γ.val_inv, ← Matrix.vecMul_vecMul, hvec,
    Matrix.zero_vecMul]; rfl)

/-- The automorphy factor of $\gamma \in \mathrm{GL}_r(K_\infty)$ at a linearly independent tuple
is nonzero. -/
theorem autFactor_ne_zero {r : ℕ} (γ : GL (Fin r) (InftyField F))
    {ω : Fin r → InftyComplex F} (hω : LinearIndependent (InftyField F) ω) :
    autFactor (γ : Matrix (Fin r) (Fin r) (InftyField F)) ω ≠ 0 := by
  by_cases hr : 0 < r
  · rw [autFactor_of_pos hr]
    simpa [mulVec_map_apply] using (linearIndependent_mulVec_gl γ hω).ne_zero (lastIdx hr)
  · simp [autFactor, hr]

/-- Left action of $\mathrm{GL}_r(K_\infty)$ on $\Psi^r$ by matrix-vector multiplication. -/
def actPsi {r : ℕ} (γ : GL (Fin r) (InftyField F)) (ω : DrinfeldPsi F r) : DrinfeldPsi F r :=
  ⟨((γ : Matrix (Fin r) (Fin r) (InftyField F)).map
      (algebraMap (InftyField F) (InftyComplex F))).mulVec ω.1,
    linearIndependent_mulVec_gl γ ω.2⟩

@[simp, grind =]
theorem actPsi_val {r : ℕ} (γ : GL (Fin r) (InftyField F)) (ω : DrinfeldPsi F r) (i : Fin r) :
    (actPsi γ ω).1 i =
      ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F)
        ((γ : Matrix (Fin r) (Fin r) (InftyField F)) i j) * ω.1 j := mulVec_map_apply _ _ _

/-- `MulAction` of $\mathrm{GL}_r(K_\infty)$ on $\Psi^r$. -/
instance instMulActionDrinfeldPsi {r : ℕ} :
    MulAction (GL (Fin r) (InftyField F)) (DrinfeldPsi F r) where
  smul := actPsi
  one_smul ω := by ext i; change (actPsi 1 ω).1 i = ω.1 i; rw [actPsi_val]; simp [Matrix.one_apply]
  mul_smul γ₁ γ₂ ω := by
    ext i; change (actPsi (γ₁ * γ₂) ω).1 i = (actPsi γ₁ (actPsi γ₂ ω)).1 i
    simp_rw [actPsi_val, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

/-- Left fractional linear action of $\mathrm{GL}_r(K_\infty)$ on $\Omega^r$. -/
def actOmega {r : ℕ} (γ : GL (Fin r) (InftyField F)) (ω : DrinfeldOmega F r) : DrinfeldOmega F r :=
  (actPsi γ ω.toPsi).toOmega

@[simp, grind =]
theorem actOmega_val_of_pos {r : ℕ} (hr : 0 < r) (γ : GL (Fin r) (InftyField F))
    (ω : DrinfeldOmega F r) (i : Fin r) :
    (actOmega γ ω).1 i =
      (autFactor (γ : Matrix (Fin r) (Fin r) (InftyField F)) ω.1)⁻¹ *
        ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F)
          ((γ : Matrix (Fin r) (Fin r) (InftyField F)) i j) * ω.1 j := by
  simp [actOmega, hr, autFactor_of_pos]

private lemma sum_gl_mul_apply {r : ℕ} (γ₁ γ₂ : GL (Fin r) (InftyField F))
    (ω : Fin r → InftyComplex F) (i : Fin r) :
    ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F)
        (((γ₁ * γ₂ : GL (Fin r) (InftyField F)) : Matrix _ _ _) i j) * ω j =
    ∑ k : Fin r, algebraMap (InftyField F) (InftyComplex F) ((γ₁ : Matrix _ _ _) i k) *
      ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F) ((γ₂ : Matrix _ _ _) k j) * ω j := by
  simp_rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

/-- Cocycle identity for the automorphy factor under $\mathrm{GL}_r(K_\infty)$-multiplication. -/
theorem autFactor_mul {r : ℕ} (γ₁ γ₂ : GL (Fin r) (InftyField F)) (ω : DrinfeldOmega F r) :
    autFactor ((γ₁ * γ₂ : GL (Fin r) (InftyField F)) : Matrix (Fin r) (Fin r) (InftyField F)) ω.1 =
      autFactor (γ₁ : Matrix (Fin r) (Fin r) (InftyField F)) (actOmega γ₂ ω).1 *
        autFactor (γ₂ : Matrix (Fin r) (Fin r) (InftyField F)) ω.1 := by
  by_cases hr : 0 < r
  · have hne := autFactor_ne_zero γ₂ ω.2.1
    rw [autFactor_of_pos hr, autFactor_of_pos hr, sum_gl_mul_apply, Finset.sum_mul]
    simp_rw [actOmega_val_of_pos hr]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hne]
  · simp [autFactor, hr]

/-- `MulAction` of $\mathrm{GL}_r(K_\infty)$ on $\Omega^r$. -/
instance instMulActionDrinfeldOmega {r : ℕ} :
    MulAction (GL (Fin r) (InftyField F)) (DrinfeldOmega F r) where
  smul := actOmega
  one_smul ω := by
    ext i; change (actOmega 1 ω).1 i = ω.1 i
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    rw [actOmega_val_of_pos hr, show autFactor
        ((1 : GL (Fin r) (InftyField F)) : Matrix (Fin r) (Fin r) (InftyField F)) ω.1 = 1 by
      rw [autFactor_of_pos hr]; simp [Matrix.one_apply, ω.last_eq_one hr], inv_one, one_mul]
    simp [Matrix.one_apply]
  mul_smul γ₁ γ₂ ω := by
    ext i; change (actOmega (γ₁ * γ₂) ω).1 i = (actOmega γ₁ (actOmega γ₂ ω)).1 i
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    rw [actOmega_val_of_pos hr, actOmega_val_of_pos hr, autFactor_mul, sum_gl_mul_apply,
      _root_.mul_inv_rev]
    simp_rw [actOmega_val_of_pos hr]
    rw [show (∑ k : Fin r, algebraMap (InftyField F) (InftyComplex F) ((γ₁ : Matrix _ _ _) i k) *
          ((autFactor (γ₂ : Matrix _ _ _) ω.1)⁻¹ *
            ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F)
              ((γ₂ : Matrix _ _ _) k j) * ω.1 j)) =
        (autFactor (γ₂ : Matrix _ _ _) ω.1)⁻¹ *
          ∑ k : Fin r, algebraMap (InftyField F) (InftyComplex F) ((γ₁ : Matrix _ _ _) i k) *
            ∑ j : Fin r, algebraMap (InftyField F) (InftyComplex F)
              ((γ₂ : Matrix _ _ _) k j) * ω.1 j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- `MulAction` of $\Gamma = \mathrm{GL}_r(F[X])$ on $\Omega^r$ via `glAToKInfty`. -/
instance instMulActionGLADrinfeldOmega {r : ℕ} :
    MulAction (GL (Fin r) F[X]) (DrinfeldOmega F r) :=
  MulAction.compHom (DrinfeldOmega F r) (glAToKInfty F r)

@[simp, grind =]
theorem glA_smul_drinfeldOmega {r : ℕ} (γ : GL (Fin r) F[X]) (ω : DrinfeldOmega F r) :
    γ • ω = actOmega (glAToKInfty F r γ) ω := rfl

end PeriodSpaces

/-! ### 3. Discrete $A$-Lattices and Successive Minimal Bases (SMBs) -/

section LatticesAndSMB

variable {F : Type*} [Field F] [Finite F]

/-- The $F[X]$-period lattice $\Lambda_\omega = \sum_i F[X] \omega_i \subset C_\infty$. -/
def periodLattice {r : ℕ} (ω : Fin r → InftyComplex F) : Submodule F[X] (InftyComplex F) :=
  Submodule.span F[X] (Set.range ω)

/-- Explicit definitional unfolding of `DrinfeldModular.periodLattice`. -/
theorem periodLattice_def {r : ℕ} (ω : Fin r → InftyComplex F) :
    periodLattice ω = Submodule.span F[X] (Set.range ω) := rfl

/-- Membership in `periodLattice ω` as an $F[X]$-linear combination. -/
theorem mem_periodLattice_iff {r : ℕ} {ω : Fin r → InftyComplex F} {x : InftyComplex F} :
    x ∈ periodLattice ω ↔ ∃ a : Fin r → F[X], ∑ i, a i • ω i = x := by
  rw [periodLattice_def, Submodule.mem_span_range_iff_exists_fun]

/-- Every generator $\omega_i$ lies in `periodLattice ω`. -/
theorem mem_periodLattice_self {r : ℕ} (ω : Fin r → InftyComplex F) (i : Fin r) :
    ω i ∈ periodLattice ω := Submodule.subset_span ⟨i, rfl⟩

/-- Scaling a tuple by $c \in C_\infty$ scales its period lattice by `LinearMap.mulLeft F[X] c`. -/
theorem periodLattice_const_mul {r : ℕ} (c : InftyComplex F) (ω : Fin r → InftyComplex F) :
    periodLattice (fun i ↦ c * ω i) = (periodLattice ω).map (LinearMap.mulLeft F[X] c) := by
  rw [periodLattice_def, periodLattice_def, Submodule.map_span, ← Set.range_comp]; rfl

/-- Left multiplication by $\gamma \in \mathrm{GL}_r(F[X])$ preserves the period lattice. -/
theorem periodLattice_glA_mulVec {r : ℕ} (γ : GL (Fin r) F[X]) (ω : Fin r → InftyComplex F) :
    periodLattice (((glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)).map
      (algebraMap (InftyField F) (InftyComplex F))).mulVec ω) = periodLattice ω := by
  have hle : ∀ (δ : GL (Fin r) F[X]) (v : Fin r → InftyComplex F),
      periodLattice (((glAToKInfty F r δ : Matrix (Fin r) (Fin r) (InftyField F)).map
        (algebraMap (InftyField F) (InftyComplex F))).mulVec v) ≤ periodLattice v := fun δ v ↦ by
    rw [periodLattice_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_periodLattice_iff]
    refine ⟨fun j ↦ (δ : Matrix (Fin r) (Fin r) F[X]) i j, ?_⟩
    rw [mulVec_map_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Algebra.smul_def, glAToKInfty_apply,
        IsScalarTower.algebraMap_apply F[X] (InftyField F) (InftyComplex F)]
  refine le_antisymm (hle γ ω) ?_
  have hinv := hle γ⁻¹ (((glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)).map
      (algebraMap (InftyField F) (InftyComplex F))).mulVec ω)
  have hprod :
      ((glAToKInfty F r γ⁻¹ : Matrix (Fin r) (Fin r) (InftyField F)).map
        (algebraMap (InftyField F) (InftyComplex F))) *
      ((glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)).map
        (algebraMap (InftyField F) (InftyComplex F))) = 1 := by
    change (algebraMap (InftyField F) (InftyComplex F)).mapMatrix
        (glAToKInfty F r γ⁻¹ : Matrix (Fin r) (Fin r) (InftyField F)) *
      (algebraMap (InftyField F) (InftyComplex F)).mapMatrix
        (glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)) = 1
    rw [← map_mul, ← Matrix.GeneralLinearGroup.coe_mul, ← map_mul, inv_mul_cancel,
      map_one, Matrix.GeneralLinearGroup.coe_one, map_one]
  rwa [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec] at hinv

/-- For $\gamma \in \mathrm{GL}_r(F[X])$ and $\omega \in \Omega^r$,
$\Lambda_{\gamma \cdot \omega} = \mathrm{aut}(\gamma, \omega)^{-1} \Lambda_\omega$. -/
theorem periodLattice_actOmega {r : ℕ} (γ : GL (Fin r) F[X]) (ω : DrinfeldOmega F r) :
    periodLattice (actOmega (glAToKInfty F r γ) ω).1 =
      (periodLattice ω.1).map (LinearMap.mulLeft F[X]
        (autFactor (glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)) ω.1)⁻¹) := by
  by_cases hr : 0 < r
  · rw [show (actOmega (glAToKInfty F r γ) ω).1 =
        fun i ↦ (autFactor (glAToKInfty F r γ : Matrix _ _ _) ω.1)⁻¹ *
          (((glAToKInfty F r γ : Matrix _ _ _).map
            (algebraMap (InftyField F) (InftyComplex F))).mulVec ω.1 i) from
      funext fun i ↦ by rw [actOmega_val_of_pos hr, mulVec_map_apply],
      periodLattice_const_mul, periodLattice_glA_mulVec]
  · obtain rfl : r = 0 := by omega
    ext x; simp [periodLattice]

/-- An $A$-lattice in $C_\infty$ is a finitely generated discrete $F[X]$-submodule. -/
def IsALattice (Λ : Submodule F[X] (InftyComplex F)) : Prop :=
  Module.Finite F[X] Λ ∧ ∀ R : ℝ, {x ∈ Λ | ‖x‖ ≤ R}.Finite

/-- Explicit definitional unfolding of `DrinfeldModular.IsALattice`. -/
theorem isALattice_def (Λ : Submodule F[X] (InftyComplex F)) :
    IsALattice Λ ↔ Module.Finite F[X] Λ ∧ ∀ R : ℝ, {x ∈ Λ | ‖x‖ ≤ R}.Finite := Iff.rfl

/-- Every $K_\infty$-linearly independent tuple spans a discrete $F[X]$-lattice. -/
theorem isALattice_periodLattice {r : ℕ} (ω : DrinfeldPsi F r) :
    IsALattice (periodLattice ω.1) := by
  refine ⟨by rw [periodLattice_def]; exact Module.Finite.span_of_finite F[X] (Set.finite_range ω.1),
    fun R ↦ ?_⟩
  let f : (Fin r → InftyField F) →ₗ[InftyField F] InftyComplex F :=
    Fintype.linearCombination (InftyField F) ω.1
  obtain ⟨K, _, hanti⟩ := f.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp ω.2))
  refine ((Set.Finite.pi fun _ ↦ finite_poly_norm_le ((K : ℝ) * R)).image
      (fun a : Fin r → F[X] ↦ ∑ i, a i • ω.1 i)).subset fun x ⟨hx_span, hx_norm⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := mem_periodLattice_iff.mp hx_span
  refine ⟨a, fun i _ ↦ ?_, rfl⟩
  let aK : Fin r → InftyField F := fun j ↦ algebraMap F[X] (InftyField F) (a j)
  have hdist := hanti.le_mul_dist aK 0
  simp only [dist_zero_right, map_zero] at hdist
  rw [show f aK = ∑ j, a j • ω.1 j from (sum_poly_smul_eq Finset.univ a ω.1).symm] at hdist
  exact (norm_le_pi_norm aK i).trans
    (hdist.trans (mul_le_mul_of_nonneg_left hx_norm K.coe_nonneg))

private lemma algebraMap_poly_K_injective :
    Function.Injective (algebraMap F[X] (InftyField F)) := by
  rw [IsScalarTower.algebraMap_eq F[X] (RatFunc F) (InftyField F)]
  exact (RingHom.injective (algebraMap (RatFunc F) (InftyField F))).comp
    (RatFunc.algebraMap_injective F)

private lemma linearIndependent_K_of_isALattice {r : ℕ}
    {Λ : Submodule F[X] (InftyComplex F)} {v : Fin r → InftyComplex F}
    (hv_span : periodLattice v = Λ) (hΛ : IsALattice Λ) (hv_A : LinearIndependent F[X] v) :
    LinearIndependent (InftyField F) v := by
  rw [Fintype.linearIndependent_iff]; intro a ha; by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact hne h
  let M : ℝ := ((Finset.univ.sup fun i ↦ ‖v i‖₊ : ℝ≥0) : ℝ) + 1
  let T : InftyField F := algebraMap F[X] (InftyField F) Polynomial.X
  have hT : ‖T‖ = (Nat.card F : ℝ) := by simp [T, InftyField.norm_polynomial F Polynomial.X_ne_zero]
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  choose p hp using fun (n : ℕ) (i : Fin r) ↦
    (InftyField.existsUnique_polynomial_add_norm_lt_one F (T ^ n * a i)).exists
  let x : ℕ → InftyComplex F := fun n ↦ ∑ i, p n i • v i
  have hx_norm : ∀ n, ‖x n‖ ≤ M := fun n ↦ by
    have hTn : ∑ i, (T ^ n * a i) • v i = 0 := by
      rw [show (∑ i, (T ^ n * a i) • v i) = T ^ n • ∑ i, a i • v i by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _, ha, smul_zero]
    rw [show x n = -(∑ i, (T ^ n * a i - algebraMap F[X] (InftyField F) (p n i)) • v i) by
      rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib, ← hTn]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_smul, poly_smul_eq]; abel, norm_neg]
    refine norm_sum_le_of_forall Finset.univ _ (by positivity) fun i _ ↦ by
      rw [norm_smul_K]
      have h1 := mul_le_mul_of_nonneg_right (hp n i).le (norm_nonneg (v i))
      have h2 : ‖v i‖ ≤ ((Finset.univ.sup fun j ↦ ‖v j‖₊ : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖v j‖₊) (Finset.mem_univ i))
      linarith
  have ha_pos : 0 < ‖a i₀‖ := norm_pos_iff.mpr hi₀
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖a i₀‖)
  have hN_pow : 1 / ‖a i₀‖ < (Nat.card F : ℝ) ^ N :=
    hN.trans ((by exact_mod_cast Nat.lt_two_pow_self : (N : ℝ) < (2 : ℝ) ^ N).trans_le
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (Finite.one_lt_card (α := F))) N))
  have hp_norm : ∀ n ≥ N, ‖algebraMap F[X] (InftyField F) (p n i₀)‖ =
      (Nat.card F : ℝ) ^ n * ‖a i₀‖ := fun n hn ↦ by
    have hgt1 : 1 < ‖T ^ n * a i₀‖ := by
      rw [norm_mul, norm_pow, hT]
      exact (div_lt_iff₀ ha_pos).mp (hN_pow.trans_le (pow_le_pow_right₀ hq.le hn))
    have heq := norm_add_eq_left_of_lt (InftyField.isNonarchimedean F)
      (by rw [norm_neg]; exact (hp n i₀).trans hgt1 :
        ‖-(T ^ n * a i₀ - algebraMap F[X] (InftyField F) (p n i₀))‖ < ‖T ^ n * a i₀‖)
    rw [show T ^ n * a i₀ + -(T ^ n * a i₀ - algebraMap F[X] (InftyField F) (p n i₀)) =
      algebraMap F[X] (InftyField F) (p n i₀) by ring] at heq
    rw [heq, norm_mul, norm_pow, hT]
  have hx_inj : Function.Injective (fun k : ℕ ↦ x (N + k)) := fun k₁ k₂ hkx ↦ by
    have hp_eq : p (N + k₁) = p (N + k₂) := funext fun i ↦ sub_eq_zero.mp <|
      Fintype.linearIndependent_iff.mp hv_A _ ((by
        simp_rw [sub_smul, Finset.sum_sub_distrib]; rfl :
        ∑ j, (p (N + k₁) j - p (N + k₂) j) • v j = x (N + k₁) - x (N + k₂)).trans
        (sub_eq_zero.mpr hkx)) i
    have hNk := (pow_right_strictMono₀ hq).injective (mul_right_cancel₀ ha_pos.ne' (by
      rw [← hp_norm (N + k₁) (Nat.le_add_right N k₁),
        ← hp_norm (N + k₂) (Nat.le_add_right N k₂), hp_eq] :
      (Nat.card F : ℝ) ^ (N + k₁) * ‖a i₀‖ = (Nat.card F : ℝ) ^ (N + k₂) * ‖a i₀‖))
    omega
  exact (Set.infinite_range_of_injective hx_inj) ((hΛ.2 M).subset
    (by rintro _ ⟨k, rfl⟩; exact ⟨hv_span ▸ mem_periodLattice_iff.mpr ⟨p (N + k), rfl⟩, hx_norm _⟩))

/-- A submodule $\Lambda \subset C_\infty$ is an $A$-lattice iff $\Lambda = \Lambda_\omega$ for
some $\omega \in \Psi^r$. -/
theorem isALattice_iff_exists_drinfeldPsi (Λ : Submodule F[X] (InftyComplex F)) :
    IsALattice Λ ↔ ∃ (r : ℕ) (ω : DrinfeldPsi F r), Λ = periodLattice ω.1 := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨_, ω, h⟩ ↦ h ▸ isALattice_periodLattice ω⟩
  have : Module.Finite F[X] Λ := hΛ.1
  have : Module.IsTorsionFree F[X] (InftyComplex F) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hax ↦
      (mul_eq_zero.mp (Algebra.smul_def a x ▸ hax)).imp
        (fun h ↦ (injective_iff_map_eq_zero _).mp (by
          rw [IsScalarTower.algebraMap_eq F[X] (InftyField F) (InftyComplex F)]
          exact (RingHom.injective (algebraMap (InftyField F) (InftyComplex F))).comp
            algebraMap_poly_K_injective) a h) id
  have : Module.Free F[X] Λ := Module.free_of_finite_type_torsion_free'
  let b' := (Module.Free.chooseBasis F[X] Λ).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex F[X] Λ))
  let v : Fin _ → InftyComplex F := fun i ↦ (b' i : InftyComplex F)
  have hv_span : periodLattice v = Λ := by
    rw [periodLattice_def, show Submodule.span F[X] (Set.range v) = Submodule.map Λ.subtype ⊤ by
      rw [← b'.span_eq, Submodule.map_span, ← Set.range_comp]; rfl, Submodule.map_top,
      Submodule.range_subtype]
  exact ⟨_, ⟨v, linearIndependent_K_of_isALattice hv_span hΛ
    (b'.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ))⟩, hv_span.symm⟩

/-- A successive minimal basis (SMB) of $\Lambda \subset C_\infty$ is a $K_\infty$-orthogonal
$F[X]$-basis of $\Lambda$ arranged in nondecreasing order of norm. -/
def IsSMB {r : ℕ} (Λ : Submodule F[X] (InftyComplex F)) (b : Fin r → InftyComplex F) : Prop :=
  periodLattice b = Λ ∧ IsKInftyOrthogonal b ∧ Monotone (fun i ↦ ‖b i‖) ∧ ∀ i, b i ≠ 0

/-- Explicit definitional unfolding of `DrinfeldModular.IsSMB`. -/
theorem isSMB_def {r : ℕ} (Λ : Submodule F[X] (InftyComplex F)) (b : Fin r → InftyComplex F) :
    IsSMB Λ b ↔
      periodLattice b = Λ ∧ IsKInftyOrthogonal b ∧ Monotone (fun i ↦ ‖b i‖) ∧ ∀ i, b i ≠ 0 :=
  Iff.rfl

/-- An SMB is $K_\infty$-linearly independent. -/
theorem IsSMB.linearIndependent {r : ℕ} {Λ : Submodule F[X] (InftyComplex F)}
    {b : Fin r → InftyComplex F} (hb : IsSMB Λ b) :
    LinearIndependent (InftyField F) b := hb.2.1.linearIndependent hb.2.2.2

private lemma linearIndependent_poly_of_K {r : ℕ} {v : Fin r → InftyComplex F}
    (hv : LinearIndependent (InftyField F) v) : LinearIndependent F[X] v :=
  Fintype.linearIndependent_iff.mpr fun a ha i ↦ algebraMap_poly_K_injective <| by
    rw [map_zero]; exact Fintype.linearIndependent_iff.mp hv _ (by rwa [← sum_poly_smul_eq]) i

/-- An SMB is also $F[X]$-linearly independent. -/
theorem IsSMB.linearIndependent_poly {r : ℕ} {Λ : Submodule F[X] (InftyComplex F)}
    {b : Fin r → InftyComplex F} (hb : IsSMB Λ b) :
    LinearIndependent F[X] b := linearIndependent_poly_of_K hb.linearIndependent

/-! #### Inductive existence of a Successive Minimal Basis -/

private lemma exists_min_norm_of_isALattice {Λ : Submodule F[X] (InftyComplex F)}
    (hΛ : IsALattice Λ) {S : Set (InftyComplex F)} (hS_sub : S ⊆ (Λ : Set (InftyComplex F)))
    (hS_ne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ ‖y‖ := by
  obtain ⟨x₀, hx₀⟩ := hS_ne
  have hB : (S ∩ {z ∈ Λ | ‖z‖ ≤ ‖x₀‖}).Finite := (hΛ.2 ‖x₀‖).subset Set.inter_subset_right
  obtain ⟨x, hxB, hxmin⟩ := Finset.exists_min_image hB.toFinset (fun z ↦ ‖z‖)
    ((Set.Finite.toFinset_nonempty hB).mpr ⟨x₀, hx₀, hS_sub hx₀, le_rfl⟩)
  rw [Set.Finite.mem_toFinset] at hxB
  exact ⟨x, hxB.1, fun y hy ↦ if hle : ‖y‖ ≤ ‖x₀‖ then
      hxmin y ((Set.Finite.mem_toFinset hB).mpr ⟨hy, hS_sub hy, hle⟩)
    else hxB.2.2.trans (not_le.mp hle).le⟩

private lemma greedy_orthog_and_monotone {Λ : Submodule F[X] (InftyComplex F)}
    {k : ℕ} {b : Fin k → InftyComplex F} (hb_mem : ∀ i, b i ∈ Λ)
    (hb_not : ∀ i : Fin k, b i ∉ Submodule.span F[X] {b j | j < i})
    (hb_min : ∀ i : Fin k, ∀ y ∈ Λ, y ∉ Submodule.span F[X] {b j | j < i} → ‖b i‖ ≤ ‖y‖) :
    IsKInftyOrthogonal b ∧ Monotone (fun i ↦ ‖b i‖) ∧ ∀ i, b i ≠ 0 := by
  have hb_ne : ∀ i, b i ≠ 0 := fun i h0 ↦ hb_not i (h0 ▸ Submodule.zero_mem _)
  have hb_mono : Monotone (fun i ↦ ‖b i‖) := fun i j hij ↦
    hb_min i (b j) (hb_mem j) fun hmem ↦ hb_not j (Submodule.span_mono
      (fun _ hz ↦ by rcases hz with ⟨m, hm, rfl⟩; exact ⟨m, lt_of_lt_of_le hm hij, rfl⟩) hmem)
  refine ⟨fun a ↦ le_antisymm (norm_sum_le_of_forall Finset.univ _ (NNReal.coe_nonneg _)
    fun i _ ↦ NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖a j • b j‖₊) (Finset.mem_univ i)))
    ?_, hb_mono, hb_ne⟩
  by_contra hlt; push Not at hlt
  set M : ℝ≥0 := Finset.univ.sup fun i ↦ ‖a i • b i‖₊
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (norm_nonneg _) hlt
  have hne_u : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra h; simp [M, Finset.not_nonempty_iff_eq_empty.mp h] at hM_pos
  let T : Finset (Fin k) := Finset.univ.filter fun i ↦ ‖a i • b i‖₊ = M
  have hT_ne : T.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne_u (fun j ↦ ‖a j • b j‖₊)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  let m : Fin k := T.max' hT_ne
  have hm_eq : ‖a m • b m‖ = (M : ℝ) :=
    congrArg ((↑) : ℝ≥0 → ℝ) (Finset.mem_filter.mp (Finset.max'_mem T hT_ne)).2
  have hm_mul : ‖a m‖ * ‖b m‖ = (M : ℝ) := by rw [← norm_smul_K, hm_eq]
  have ham_ne : a m ≠ 0 := fun h0 ↦ by rw [h0, zero_smul, norm_zero] at hm_eq; linarith
  let c : Fin k → InftyField F := fun j ↦ (a m)⁻¹ * a j
  have hcsum_lt : ‖∑ j, c j • b j‖ < ‖b m‖ := by
    rw [show (∑ j, c j • b j) = (a m)⁻¹ • ∑ j, a j • b j by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _,
      norm_smul_K, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr ham_ne), hm_mul]; exact hlt
  choose p hp using fun j : Fin k ↦
    (InftyField.existsUnique_polynomial_add_norm_lt_one F (c j)).exists
  let y : InftyComplex F := b m + ∑ j ∈ Finset.univ.filter (· < m), p j • b j
  have hy_not : y ∉ Submodule.span F[X] {b j | j < m} := fun hy_in ↦ hb_not m <|
    (show b m = y - ∑ j ∈ Finset.univ.filter (· < m), p j • b j by simp [y]) ▸
      Submodule.sub_mem _ hy_in (Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ (p j) (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩))
  have hy_eq : y = (∑ j, c j • b j) -
      ∑ j ∈ Finset.univ.filter (· < m), (c j - algebraMap F[X] (InftyField F) (p j)) • b j -
      ∑ j ∈ Finset.univ.filter (m < ·), c j • b j := by
    have hsplit : ∑ j : Fin k, c j • b j = b m + ∑ j ∈ Finset.univ.filter (· < m), c j • b j +
        ∑ j ∈ Finset.univ.filter (m < ·), c j • b j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), show c m = 1 from inv_mul_cancel₀ ham_ne,
        one_smul, show Finset.univ.erase m = Finset.univ.filter (· < m) ∪ Finset.univ.filter (m < ·)
          by ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt,
        Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_trans h1 h2).false),
        add_assoc]
    rw [hsplit, show ∑ j ∈ Finset.univ.filter (· < m),
        (c j - algebraMap F[X] (InftyField F) (p j)) • b j =
        (∑ j ∈ Finset.univ.filter (· < m), c j • b j) -
          ∑ j ∈ Finset.univ.filter (· < m), p j • b j by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_smul, poly_smul_eq]]; simp only [y]; abel
  have hbm_pos : 0 < ‖b m‖ := norm_pos_iff.mpr (hb_ne m)
  have hlt_lt := norm_sum_lt_of_forall (Finset.univ.filter (· < m))
    (fun j ↦ (c j - algebraMap F[X] (InftyField F) (p j)) • b j) hbm_pos fun j hj ↦ by
      rw [norm_smul_K]; exact (mul_lt_mul_of_pos_right (hp j) (norm_pos_iff.mpr (hb_ne j))).trans_le
        (by rw [one_mul]; exact hb_mono (Finset.mem_filter.mp hj).2.le)
  have hgt_lt := norm_sum_lt_of_forall (Finset.univ.filter (m < ·)) (fun j ↦ c j • b j) hbm_pos
    fun j hj ↦ by
      rw [norm_smul_K, show ‖c j‖ * ‖b j‖ = ‖a m‖⁻¹ * ‖a j • b j‖ by
        simp [c, norm_smul_K, mul_assoc], inv_mul_lt_iff₀ (norm_pos_iff.mpr ham_ne), hm_mul]
      exact NNReal.coe_lt_coe.mpr (lt_of_le_of_ne
        (Finset.le_sup (f := fun i ↦ ‖a i • b i‖₊) (Finset.mem_univ j)) fun heq ↦
          not_lt_of_ge (Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩))
            (Finset.mem_filter.mp hj).2)
  exact not_lt_of_ge (hb_min m y (Λ.add_mem (hb_mem m)
    (Λ.sum_mem fun j _ ↦ Λ.smul_mem (p j) (hb_mem j))) hy_not) (by
    rw [hy_eq, sub_eq_add_neg, sub_eq_add_neg]
    exact (InftyComplex.isNonarchimedean F _ _).trans_lt (max_lt
      ((InftyComplex.isNonarchimedean F _ _).trans_lt (max_lt hcsum_lt (by rwa [norm_neg])))
      (by rwa [norm_neg])))

private lemma exists_greedy_basis {r : ℕ} (ω : DrinfeldPsi F r) :
    ∃ b : Fin r → InftyComplex F, (∀ i, b i ∈ periodLattice ω.1) ∧
      (∀ i : Fin r, b i ∉ Submodule.span F[X] {b j | j < i}) ∧
      (∀ i : Fin r, ∀ y ∈ periodLattice ω.1,
        y ∉ Submodule.span F[X] {b j | j < i} → ‖b i‖ ≤ ‖y‖) := by
  have hΛ : IsALattice (periodLattice ω.1) := isALattice_periodLattice ω
  suffices hstep : ∀ k : ℕ, k ≤ r →
      ∃ b : Fin k → InftyComplex F, (∀ i, b i ∈ periodLattice ω.1) ∧
        (∀ i : Fin k, b i ∉ Submodule.span F[X] {b j | j < i}) ∧
        (∀ i : Fin k, ∀ y ∈ periodLattice ω.1,
          y ∉ Submodule.span F[X] {b j | j < i} → ‖b i‖ ≤ ‖y‖) from hstep r le_rfl
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hkr; obtain ⟨b, hb_mem, hb_not, hb_min⟩ := ih (Nat.le_of_succ_le hkr)
    have hne_diff : ((periodLattice ω.1 : Set (InftyComplex F)) \
        (Submodule.span F[X] (Set.range b) : Set (InftyComplex F))).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hsubK : Submodule.span (InftyField F) (Set.range ω.1) ≤
          Submodule.span (InftyField F) (Set.range b) := Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
        hi ▸ mem_span_K_of_mem_span_poly (hempty (mem_periodLattice_self ω.1 i))
      have : Module.Finite (InftyField F) (Submodule.span (InftyField F) (Set.range b)) :=
        Module.Finite.span_of_finite (InftyField F) (Set.finite_range b)
      have hle_fin := Submodule.finrank_mono hsubK
      rw [finrank_span_eq_card ω.2, Fintype.card_fin] at hle_fin
      have hfin_b : Module.finrank (InftyField F)
          (Submodule.span (InftyField F) (Set.range b)) ≤ k := by
        simpa [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := InftyField F) b
      omega
    obtain ⟨x, ⟨hx_mem, hx_not⟩, hx_min⟩ :=
      exists_min_norm_of_isALattice hΛ Set.sdiff_subset hne_diff
    let b' : Fin (k + 1) → InftyComplex F := Fin.snoc b x
    have hlt : ∀ {i : Fin (k + 1)} (hi : i.1 < k), b' i = b ⟨i.1, hi⟩ := fun hi ↦ by
      simp [b', Fin.snoc, hi, Fin.castLT]
    have hlast : ∀ {i : Fin (k + 1)}, ¬ i.1 < k → i = Fin.last k := fun {i} hi ↦
      Fin.ext (by simp only [Fin.val_last]; have := i.2; omega)
    have hset : ∀ i : Fin (k + 1),
        {b' j | j < i} = if h : i.1 < k then {b j | j < ⟨i.1, h⟩} else Set.range b := fun i ↦ by
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte]; ext z
        exact ⟨fun ⟨j, hji, h⟩ ↦ ⟨⟨j.1, lt_trans hji hi⟩, hji, h ▸ (hlt (lt_trans hji hi)).symm⟩,
          fun ⟨j, hji, h⟩ ↦ ⟨j.castSucc, hji, by simpa [b'] using h⟩⟩
      · simp only [hi, ↓reduceDIte]; rw [hlast hi]; ext z
        exact ⟨fun ⟨j, hji, h⟩ ↦ ⟨⟨j.1, hji⟩, h ▸ (hlt hji).symm⟩,
          fun ⟨j, h⟩ ↦ ⟨j.castSucc, j.2, by simpa [b'] using h⟩⟩
    refine ⟨b', fun i ↦ ?_, fun i ↦ ?_, fun i y hy hynot ↦ ?_⟩
    · by_cases hi : i.1 < k
      · rw [hlt hi]; exact hb_mem ⟨i.1, hi⟩
      · rw [hlast hi]; simpa [b'] using hx_mem
    · rw [hset i]; by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte]; rw [hlt hi]; exact hb_not ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]; rw [hlast hi]; simpa [b'] using hx_not
    · rw [hset i] at hynot; by_cases hi : i.1 < k
      · simp only [hi, ↓reduceDIte] at hynot; rw [hlt hi]; exact hb_min ⟨i.1, hi⟩ y hy hynot
      · simp only [hi, ↓reduceDIte] at hynot; rw [hlast hi]; simpa [b'] using hx_min y ⟨hy, hynot⟩

/-- Existence of a successive minimal basis for every `periodLattice ω.1`
(`ω : DrinfeldPsi F r`). -/
theorem exists_isSMB {r : ℕ} (ω : DrinfeldPsi F r) :
    ∃ b : Fin r → InftyComplex F, IsSMB (periodLattice ω.1) b := by
  obtain ⟨b, hb_mem, hb_not, hb_min⟩ := exists_greedy_basis ω
  obtain ⟨hb_orth, hb_mono, hb_ne⟩ := greedy_orthog_and_monotone hb_mem hb_not hb_min
  refine ⟨b, le_antisymm
    (by rw [periodLattice_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hb_mem i) ?_,
    hb_orth, hb_mono, hb_ne⟩
  have : Module.Finite (InftyField F) (Submodule.span (InftyField F) (Set.range ω.1)) :=
    Module.Finite.span_of_finite (InftyField F) (Set.finite_range ω.1)
  have hb_K_eq := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ mem_span_K_of_mem_span_poly (hb_mem i) :
      Submodule.span (InftyField F) (Set.range b) ≤ Submodule.span (InftyField F) (Set.range ω.1))
    (by rw [finrank_span_eq_card (hb_orth.linearIndependent hb_ne), finrank_span_eq_card ω.2])
  intro z hz
  have hzK : z ∈ Submodule.span (InftyField F) (Set.range b) :=
    hb_K_eq.symm ▸ mem_span_K_of_mem_span_poly hz
  rw [Submodule.mem_span_range_iff_exists_fun] at hzK; obtain ⟨c, hc⟩ := hzK
  choose p hp using fun j : Fin r ↦
    (InftyField.existsUnique_polynomial_add_norm_lt_one F (c j)).exists
  let y : InftyComplex F := z - ∑ j, p j • b j
  have hy_eq : y = ∑ j, (c j - algebraMap F[X] (InftyField F) (p j)) • b j := by
    simp only [y, ← hc, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, poly_smul_eq]
  have hy_zero : y = 0 := by
    by_contra hy_ne
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin r, c j - algebraMap F[X] (InftyField F) (p j) ≠ 0 := by
      by_contra h; push Not at h
      exact hy_ne (by rw [hy_eq]; exact Finset.sum_eq_zero fun j _ ↦ by simp [h j])
    classical
    let S : Finset (Fin r) := Finset.univ.filter fun j ↦
      c j - algebraMap F[X] (InftyField F) (p j) ≠ 0
    have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    let m : Fin r := S.max' hS_ne
    have hy_not : y ∉ Submodule.span F[X] {b j | j < m} := fun hy_in ↦ by
      have hy_K : y ∈ Submodule.span (InftyField F)
          (Set.range (fun j : {j : Fin r // j < m} ↦ b j.1)) :=
        (Submodule.span_le.mpr fun _ ⟨j, hj, h⟩ ↦ h ▸ Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩ :
          Submodule.span F[X] {b j | j < m} ≤ (Submodule.span (InftyField F)
            (Set.range (fun j : {j : Fin r // j < m} ↦ b j.1))).restrictScalars F[X]) hy_in
      rw [Submodule.mem_span_range_iff_exists_fun] at hy_K; obtain ⟨d₀, hd₀⟩ := hy_K
      let d : Fin r → InftyField F := fun j ↦ if h : j < m then d₀ ⟨j, h⟩ else 0
      have hd_sum : ∑ j, d j • b j = y := by
        have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· < m)))
          (f := fun j ↦ d j • b j) fun j _ hj ↦ by simp [d, show ¬ j < m by simpa using hj]
        rw [← hd₀, ← hsub,
          Finset.sum_subtype (Finset.univ.filter (· < m)) (p := fun j ↦ j < m) (fun _ ↦ by simp)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [d, j.2]
      have hm0 := Fintype.linearIndependent_iff.mp (hb_orth.linearIndependent hb_ne)
        (fun j ↦ (c j - algebraMap F[X] (InftyField F) (p j)) - d j) (by
          rw [show (∑ j, ((c j - algebraMap F[X] (InftyField F) (p j)) - d j) • b j) =
            (∑ j, (c j - algebraMap F[X] (InftyField F) (p j)) • b j) - ∑ j, d j • b j by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ sub_smul _ _ _,
            ← hy_eq, hd_sum, sub_self]) m
      simp only [d, lt_irrefl, ↓reduceDIte, sub_zero] at hm0
      exact (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2 hm0
    have hy_lt : ‖y‖ < ‖b m‖ := by
      rw [hy_eq, hb_orth]
      refine NNReal.coe_lt_coe.mpr ((Finset.sup_lt_iff (nnNorm_pos.mpr (hb_ne m))).mpr fun j _ ↦ ?_)
      rw [← NNReal.coe_lt_coe]
      change ‖(c j - algebraMap F[X] (InftyField F) (p j)) • b j‖ < ‖b m‖
      by_cases hjS : j ∈ S
      · rw [norm_smul_K]
        exact (mul_lt_mul_of_pos_right (hp j) (norm_pos_iff.mpr (hb_ne j))).trans_le
          (by rw [one_mul]; exact hb_mono (Finset.le_max' S j hjS))
      · have hj0 : c j - algebraMap F[X] (InftyField F) (p j) = 0 := by
          by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [hj0, norm_pos_iff.mpr (hb_ne m)]
    exact not_lt_of_ge (hb_min m y (Submodule.sub_mem _ hz (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (p j) (hb_mem j))) hy_not) hy_lt
  exact mem_periodLattice_iff.mpr ⟨p, (sub_eq_zero.mp hy_zero).symm⟩

/-- Invariance of the SMB norm sequence: any two SMBs of the same lattice share the same norms. -/
theorem IsSMB.norm_eq_of_isSMB {r : ℕ} {Λ : Submodule F[X] (InftyComplex F)}
    {b b' : Fin r → InftyComplex F} (hb : IsSMB Λ b) (hb' : IsSMB Λ b') (i : Fin r) :
    ‖b i‖ = ‖b' i‖ := by
  suffices hle : ∀ (u v : Fin r → InftyComplex F), IsSMB Λ u → IsSMB Λ v → ‖u i‖ ≤ ‖v i‖ from
    le_antisymm (hle b b' hb hb') (hle b' b hb' hb)
  intro u v hu hv; by_contra hlt; push Not at hlt
  have hsub : Submodule.span (InftyField F)
        (Set.range (v ∘ (Subtype.val : {j : Fin r // j ≤ i} → _))) ≤
      Submodule.span (InftyField F)
        (Set.range (u ∘ (Subtype.val : {j : Fin r // j < i} → _))) := by
    rw [Submodule.span_le]; rintro _ ⟨⟨j, hji⟩, rfl⟩
    obtain ⟨a, ha⟩ := mem_periodLattice_iff.mp
      (show v j ∈ periodLattice u by rw [hu.1, ← hv.1]; exact mem_periodLattice_self v j)
    have ha_zero : ∀ k : Fin r, i ≤ k → a k = 0 := fun k hik ↦ by
      by_contra hak
      have hterm := hu.2.1.norm_smul_le (fun m ↦ algebraMap F[X] (InftyField F) (a m)) k
      rw [← sum_poly_smul_eq, ha] at hterm
      have h4 : ‖u k‖ ≤ ‖v j‖ := (by rw [one_mul] : ‖u k‖ = 1 * ‖u k‖).trans_le
        ((mul_le_mul_of_nonneg_right (one_le_norm_poly hak) (norm_nonneg _)).trans hterm)
      linarith [hu.2.2.1 hik, hv.2.2.1 hji]
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ algebraMap F[X] (InftyField F) (a k.1), ?_⟩
    dsimp only [Function.comp_apply]; rw [← ha,
      show ∑ k : {k : Fin r // k < i}, (algebraMap F[X] (InftyField F) (a k.1)) • u k.1 =
          ∑ k ∈ Finset.univ.filter (· < i), a k • u k by
        symm; rw [sum_poly_smul_eq, Finset.sum_subtype (Finset.univ.filter (· < i))
          (p := fun k ↦ k < i) (fun _ ↦ by simp)]]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      simp [ha_zero k (not_lt.mp (by simpa using hk))]
  have : Module.Finite (InftyField F)
      (Submodule.span (InftyField F) (Set.range (u ∘ (Subtype.val : {j : Fin r // j < i} → _)))) :=
    Module.Finite.span_of_finite (InftyField F) (Set.finite_range _)
  have hfin_le := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card (hv.linearIndependent.comp Subtype.val Subtype.val_injective),
    finrank_span_eq_card (hu.linearIndependent.comp Subtype.val Subtype.val_injective)] at hfin_le
  have hcard_lt : Fintype.card {j : Fin r // j < i} < Fintype.card {j : Fin r // j ≤ i} := by
    have hsub_fin : (Finset.univ.filter (· < i)) ⊂ (Finset.univ.filter (· ≤ i)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        le_of_lt (Finset.mem_filter.mp hk).2⟩, fun heq ↦ ?_⟩
      have hi1 : i ∈ Finset.univ.filter (· ≤ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
      rw [← heq] at hi1; exact lt_irrefl i (Finset.mem_filter.mp hi1).2
    simpa [Fintype.card_subtype] using Finset.card_lt_card hsub_fin
  omega

/-- Reversing an SMB gives a $K_\infty$-orthogonal, norm-antitone basis of the same lattice. -/
theorem IsSMB.rev {r : ℕ} {Λ : Submodule F[X] (InftyComplex F)} {b : Fin r → InftyComplex F}
    (hb : IsSMB Λ b) :
    periodLattice (b ∘ Fin.rev) = Λ ∧ IsKInftyOrthogonal (b ∘ Fin.rev) ∧
      Antitone (fun i ↦ ‖(b ∘ Fin.rev) i‖) ∧ ∀ i, (b ∘ Fin.rev) i ≠ 0 :=
  ⟨by rw [periodLattice_def, Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ,
      ← periodLattice_def, hb.1],
    hb.2.1.comp_equiv Fin.revPerm, fun _ _ hij ↦ hb.2.2.1 (Fin.rev_le_rev.mpr hij),
    fun i ↦ hb.2.2.2 (Fin.rev i)⟩

private lemma exists_glA_mulVec_eq_of_periodLattice_eq {r : ℕ} {u v : Fin r → InftyComplex F}
    (hu : LinearIndependent F[X] u) (hv : LinearIndependent F[X] v)
    (heq : periodLattice u = periodLattice v) :
    ∃ γ : GL (Fin r) F[X],
      ((glAToKInfty F r γ : Matrix (Fin r) (Fin r) (InftyField F)).map
        (algebraMap (InftyField F) (InftyComplex F))).mulVec u = v := by
  choose A hA using fun i ↦ mem_periodLattice_iff.mp (heq ▸ mem_periodLattice_self v i)
  choose B hB using fun i ↦ mem_periodLattice_iff.mp (heq.symm ▸ mem_periodLattice_self u i)
  have hmul_one : ∀ (P Q : Matrix (Fin r) (Fin r) F[X]) (w z : Fin r → InftyComplex F),
      LinearIndependent F[X] w → (∀ i, ∑ j, P i j • z j = w i) →
      (∀ i, ∑ j, Q i j • w j = z i) → P * Q = 1 := fun P Q w z hw hP hQ ↦ Matrix.ext fun i k ↦ by
    have hsum : ∑ j, (P * Q) i j • w j = w i := by
      rw [show (∑ j, (P * Q) i j • w j) = ∑ m, P i m • ∑ j, Q m j • w j by
        simp_rw [Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
        exact Finset.sum_comm]
      simpa [hQ] using hP i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hw
      (fun j ↦ (P * Q) i j - (1 : Matrix (Fin r) (Fin r) F[X]) i j) (by
        simp only [sub_smul, Finset.sum_sub_distrib, hsum, Matrix.one_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]) k)
  refine ⟨⟨Matrix.of A, Matrix.of B, hmul_one _ _ v u hv hA hB, hmul_one _ _ u v hu hB hA⟩, ?_⟩
  ext i; rw [mulVec_map_apply]
  simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply F[X] (InftyField F) (InftyComplex F)]
    using hA i

end LatticesAndSMB

/-! ### 4. Fundamental Domain $\mathbf{F}^r$, Distinguished Subdomains, and Bruhat–Tits Norm -/

section FundamentalDomain

variable (F : Type*) [Field F] [Finite F]

/-- The fundamental domain $\mathbf{F}^r \subset \Omega^r$: $K_\infty$-orthogonal normalized tuples
with $\|\omega_0\| \ge \dots \ge \|\omega_{r-1}\| = 1$. -/
def FundamentalDomain (r : ℕ) : Set (DrinfeldOmega F r) :=
  {ω | IsKInftyOrthogonal ω.1 ∧ Antitone (fun i ↦ ‖ω.1 i‖)}

/-- Membership characterization for `DrinfeldModular.FundamentalDomain`. -/
theorem mem_fundamentalDomain_iff {r : ℕ} {ω : DrinfeldOmega F r} :
    ω ∈ FundamentalDomain F r ↔ IsKInftyOrthogonal ω.1 ∧ Antitone (fun i ↦ ‖ω.1 i‖) := Iff.rfl

/-- A fundamental index $\mathbf{k} \in \mathbb{N}^r$ satisfies $k_0 \ge \dots \ge k_{r-1} = 0$. -/
def IsFundamentalIndex (r : ℕ) (k : Fin r → ℕ) : Prop :=
  Antitone k ∧ ∀ hr : 0 < r, k (lastIdx hr) = 0

/-- Explicit definitional unfolding of `DrinfeldModular.IsFundamentalIndex`. -/
theorem isFundamentalIndex_def {r : ℕ} (k : Fin r → ℕ) :
    IsFundamentalIndex r k ↔ Antitone k ∧ ∀ hr : 0 < r, k (lastIdx hr) = 0 := Iff.rfl

/-- The distinguished subdomain $\mathbf{F}_{\mathbf{k}}^r \subset \mathbf{F}^r$:
$K_\infty$-orthogonal normalized tuples with $\|\omega_i\| = |F|^{k_i}$. -/
def DistinguishedDomain (r : ℕ) (k : Fin r → ℕ) : Set (DrinfeldOmega F r) :=
  {ω | IsKInftyOrthogonal ω.1 ∧ ∀ i, ‖ω.1 i‖ = (Nat.card F : ℝ) ^ (k i)}

/-- Membership characterization for `DrinfeldModular.DistinguishedDomain`. -/
theorem mem_distinguishedDomain_iff {r : ℕ} {k : Fin r → ℕ} {ω : DrinfeldOmega F r} :
    ω ∈ DistinguishedDomain F r k ↔
      IsKInftyOrthogonal ω.1 ∧ ∀ i, ‖ω.1 i‖ = (Nat.card F : ℝ) ^ (k i) := Iff.rfl

variable {F}

/-- Every distinguished subdomain for a fundamental index lies in `FundamentalDomain F r`. -/
theorem distinguishedDomain_subset_fundamentalDomain {r : ℕ} {k : Fin r → ℕ}
    (hk : IsFundamentalIndex r k) : DistinguishedDomain F r k ⊆ FundamentalDomain F r := fun _ hω ↦
  ⟨hω.1, fun i j hij ↦ by
    change ‖_‖ ≤ ‖_‖; rw [hω.2 i, hω.2 j]
    exact pow_le_pow_right₀ (by exact_mod_cast (Finite.one_lt_card (α := F)).le) (hk.1 hij)⟩

/-- Every coordinate of $\omega \in \mathbf{F}^r$ has norm at least $1$. -/
theorem one_le_norm_of_mem_fundamentalDomain {r : ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) (i : Fin r) : 1 ≤ ‖ω.1 i‖ := by
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have h1 : ‖ω.1 (lastIdx hr)‖ ≤ ‖ω.1 i‖ := hω.2 (Fin.le_def.mpr (by simp [lastIdx]; omega))
  rwa [ω.last_eq_one hr, norm_one] at h1

/-- Reversing an element $\omega \in \mathbf{F}^r$ yields an SMB of `periodLattice ω.1`. -/
theorem isSMB_rev_of_mem_fundamentalDomain {r : ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) : IsSMB (periodLattice ω.1) (ω.1 ∘ Fin.rev) :=
  ⟨by rw [periodLattice_def, Set.range_comp, Fin.rev_surjective.range_eq, Set.image_univ,
      ← periodLattice_def],
    hω.1.comp_equiv Fin.revPerm, fun _ _ hij ↦ hω.2 (Fin.rev_le_rev.mpr hij),
    fun i ↦ ω.entry_ne_zero (Fin.rev i)⟩

/-- Every $\omega \in \Omega^r$ is $\mathrm{GL}_r(F[X])$-equivalent to an element of
`FundamentalDomain F r`. -/
theorem exists_mem_fundamentalDomain {r : ℕ} (ω : DrinfeldOmega F r) :
    ∃ γ : GL (Fin r) F[X], actOmega (glAToKInfty F r γ) ω ∈ FundamentalDomain F r := by
  obtain ⟨b, hb⟩ := exists_isSMB ω.toPsi
  obtain ⟨γ, hγ⟩ := exists_glA_mulVec_eq_of_periodLattice_eq (linearIndependent_poly_of_K ω.2.1)
    (hb.linearIndependent_poly.comp Fin.rev Fin.rev_injective) hb.rev.1.symm
  refine ⟨γ, ?_⟩
  by_cases hr : 0 < r
  · rw [mem_fundamentalDomain_iff, show (actOmega (glAToKInfty F r γ) ω).1 =
        fun i ↦ (autFactor (glAToKInfty F r γ : Matrix _ _ _) ω.1)⁻¹ * (b ∘ Fin.rev) i from
      funext fun i ↦ by rw [actOmega_val_of_pos hr, ← mulVec_map_apply, congrFun hγ i]]
    exact ⟨hb.rev.2.1.mul_const, fun _ _ hij ↦ by
      simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hb.rev.2.2.1 hij) (norm_nonneg _)⟩
  · obtain rfl : r = 0 := by omega
    exact ⟨fun _ ↦ by simp, fun i ↦ Fin.elim0 i⟩

/-- Only finitely many $\omega' \in \mathbf{F}^r$ lie in the $\mathrm{GL}_r(F[X])$-orbit of
$\omega \in \Omega^r$. -/
theorem finite_glA_orbit_inter_fundamentalDomain {r : ℕ} (ω : DrinfeldOmega F r) :
    {ω' ∈ FundamentalDomain F r | ∃ γ : GL (Fin r) F[X],
      actOmega (glAToKInfty F r γ) ω = ω'}.Finite := by
  by_cases hr : 0 < r
  · obtain ⟨γ₀, hγ₀⟩ := exists_mem_fundamentalDomain ω
    let ω₀ := actOmega (glAToKInfty F r γ₀) ω
    suffices hfin₀ : {ω' ∈ FundamentalDomain F r | ∃ γ : GL (Fin r) F[X],
        actOmega (glAToKInfty F r γ) ω₀ = ω'}.Finite from hfin₀.subset fun ω' ⟨hω', γ, h⟩ ↦
      ⟨hω', γ * γ₀⁻¹, by change (γ * γ₀⁻¹) • (γ₀ • ω) = ω'; rw [mul_smul, inv_smul_smul]; exact h⟩
    refine Set.Finite.of_finite_image (f := Subtype.val)
      (((Set.Finite.pi fun _ ↦ (isALattice_periodLattice ω₀.toPsi).2 ‖ω₀.1 (firstIdx hr)‖).image
        (fun v i ↦ (v (lastIdx hr))⁻¹ * v i)).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨ω', ⟨hω', γ, rfl⟩, rfl⟩
    let v : Fin r → InftyComplex F := ((glAToKInfty F r γ : Matrix _ _ _).map
      (algebraMap (InftyField F) (InftyComplex F))).mulVec ω₀.1
    set c : InftyComplex F := autFactor (glAToKInfty F r γ : Matrix _ _ _) ω₀.1
    have hc_ne : c ≠ 0 := autFactor_ne_zero (glAToKInfty F r γ) ω₀.2.1
    have hv_last : v (lastIdx hr) = c := by simp [v, c, mulVec_map_apply, autFactor_of_pos hr]
    have hv_eq : ∀ i, (actOmega (glAToKInfty F r γ) ω₀).1 i = c⁻¹ * v i := fun i ↦ by
      rw [actOmega_val_of_pos hr]; exact congrArg (c⁻¹ * ·) (mulVec_map_apply _ _ i).symm
    have hsmb1 := isSMB_rev_of_mem_fundamentalDomain hγ₀
    have hsmb2 : IsSMB (periodLattice ω₀.1)
        (fun i ↦ c * ((actOmega (glAToKInfty F r γ) ω₀).1 ∘ Fin.rev) i) := by
      have hsmb' := isSMB_rev_of_mem_fundamentalDomain hω'
      refine ⟨?_, hsmb'.2.1.mul_const, fun _ _ hij ↦ by
        simp only [norm_mul]; exact mul_le_mul_of_nonneg_left (hsmb'.2.2.1 hij) (norm_nonneg c),
        fun i ↦ mul_ne_zero hc_ne (hsmb'.2.2.2 i)⟩
      rw [periodLattice_const_mul, hsmb'.1, periodLattice_actOmega, ← Submodule.map_comp,
        show (LinearMap.mulLeft F[X] c).comp (LinearMap.mulLeft F[X] c⁻¹) = LinearMap.id by
          ext x; simp [mul_inv_cancel_left₀ hc_ne], Submodule.map_id]
    have hc_norm : ‖c‖ = 1 := by
      have hrev0 : Fin.rev (firstIdx hr) = lastIdx hr := by ext; simp [Fin.rev, firstIdx, lastIdx]
      simpa only [Function.comp_apply, hrev0, DrinfeldOmega.last_eq_one, norm_one, mul_one] using
        (hsmb1.norm_eq_of_isSMB hsmb2 (firstIdx hr)).symm
    have htop : ‖ω₀.1 (firstIdx hr)‖ = ‖(actOmega (glAToKInfty F r γ) ω₀).1 (firstIdx hr)‖ := by
      have hrevL : Fin.rev (lastIdx hr) = firstIdx hr := by
        ext; simp [Fin.rev, firstIdx, lastIdx]; omega
      simpa only [Function.comp_apply, hrevL, norm_mul, hc_norm, one_mul] using
        hsmb1.norm_eq_of_isSMB hsmb2 (lastIdx hr)
    refine ⟨v, fun i _ ↦ ⟨periodLattice_glA_mulVec γ ω₀.1 ▸ mem_periodLattice_self v i, ?_⟩,
      funext fun i ↦ by simp [hv_last, hv_eq]⟩
    rw [show ‖v i‖ = ‖(actOmega (glAToKInfty F r γ) ω₀).1 i‖ by
      rw [hv_eq i, norm_mul, norm_inv, hc_norm, inv_one, one_mul], htop]
    exact hω'.2 (Fin.le_def.mpr (by simp [firstIdx]))
  · obtain rfl : r = 0 := by omega
    exact Set.toFinite _

/-- The Bruhat–Tits norm on $K_\infty^r$ attached to $\omega \in \Omega^r$:
$\|\mathbf{x}\|_\omega = \|\sum_i x_i \omega_i\|$. -/
def btNorm {r : ℕ} (ω : DrinfeldOmega F r) (x : Fin r → InftyField F) : ℝ := ‖∑ i, x i • ω.1 i‖

/-- Explicit definitional unfolding of `DrinfeldModular.btNorm`. -/
theorem btNorm_def {r : ℕ} (ω : DrinfeldOmega F r) (x : Fin r → InftyField F) :
    btNorm ω x = ‖∑ i, x i • ω.1 i‖ := rfl

/-- Nonnegativity of `DrinfeldModular.btNorm`. -/
theorem btNorm_nonneg {r : ℕ} (ω : DrinfeldOmega F r) (x : Fin r → InftyField F) :
    0 ≤ btNorm ω x := norm_nonneg _

@[simp, grind =]
theorem btNorm_eq_zero_iff {r : ℕ} (ω : DrinfeldOmega F r) (x : Fin r → InftyField F) :
    btNorm ω x = 0 ↔ x = 0 := by
  rw [btNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ Fintype.linearIndependent_iff.mp ω.2.1 x h i, by rintro rfl; simp⟩

/-- Ultrametric triangle inequality for `btNorm`. -/
theorem btNorm_add_le_max {r : ℕ} (ω : DrinfeldOmega F r) (x y : Fin r → InftyField F) :
    btNorm ω (x + y) ≤ max (btNorm ω x) (btNorm ω y) := by
  rw [btNorm_def, btNorm_def, btNorm_def,
    show (∑ i, (x + y) i • ω.1 i) = (∑ i, x i • ω.1 i) + (∑ i, y i • ω.1 i) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_smul _ _ _]
  exact InftyComplex.isNonarchimedean F _ _

@[simp, grind =]
theorem btNorm_smul {r : ℕ} (ω : DrinfeldOmega F r) (c : InftyField F) (x : Fin r → InftyField F) :
    btNorm ω (c • x) = ‖c‖ * btNorm ω x := by
  rw [btNorm_def, btNorm_def, show (∑ i, (c • x) i • ω.1 i) = c • ∑ i, x i • ω.1 i by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _, norm_smul_K]

/-- $\mathrm{GL}_r(K_\infty)$-equivariance of `btNorm`:
$\|\mathbf{x}\|_{\gamma \cdot \omega} =
\|\mathrm{aut}(\gamma, \omega)\|^{-1} \|\mathbf{x} \gamma\|_\omega$. -/
theorem btNorm_actOmega {r : ℕ} (γ : GL (Fin r) (InftyField F)) (ω : DrinfeldOmega F r)
    (x : Fin r → InftyField F) :
    btNorm (actOmega γ ω) x =
      ‖autFactor (γ : Matrix (Fin r) (Fin r) (InftyField F)) ω.1‖⁻¹ *
        btNorm ω (vecMul x (γ : Matrix (Fin r) (Fin r) (InftyField F))) := by
  by_cases hr : 0 < r
  · rw [btNorm_def, btNorm_def, show ∑ i, x i • (actOmega γ ω).1 i =
        (autFactor (γ : Matrix _ _ _) ω.1)⁻¹ * ∑ j, vecMul x (γ : Matrix _ _ _) j • ω.1 j by
      simp_rw [actOmega_val_of_pos hr, Algebra.smul_def, Matrix.vecMul, dotProduct, map_sum,
        map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_mul, norm_inv]
  · obtain rfl : r = 0 := by omega
    simp [btNorm, autFactor]

/-- Explicit sup formula for `btNorm` on `FundamentalDomain F r`. -/
theorem btNorm_eq_sup_of_mem_fundamentalDomain {r : ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) (x : Fin r → InftyField F) :
    btNorm ω x = ((Finset.univ.sup fun i ↦ ‖x i‖₊ * ‖ω.1 i‖₊ : ℝ≥0) : ℝ) := by
  rw [btNorm_def, hω.1 x]
  exact congrArg ((↑) : ℝ≥0 → ℝ) (Finset.sup_congr rfl fun i _ ↦ nnnorm_smul_K (x i) (ω.1 i))

/-- Explicit formula for `btNorm` on `DistinguishedDomain F r k`. -/
theorem btNorm_eq_sup_of_mem_distinguishedDomain {r : ℕ} {k : Fin r → ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ DistinguishedDomain F r k) (x : Fin r → InftyField F) :
    btNorm ω x = ((Finset.univ.sup fun i ↦ ‖x i‖₊ * (Nat.card F : ℝ≥0) ^ (k i) : ℝ≥0) : ℝ) := by
  rw [btNorm_def, hω.1 x]
  exact congrArg ((↑) : ℝ≥0 → ℝ) (Finset.sup_congr rfl fun i _ ↦ by
    rw [nnnorm_smul_K]; exact congrArg (‖x i‖₊ * ·) (Subtype.ext (by simpa using hω.2 i)))

/-! ### 5. Boundary Norm Estimates on $\mathbf{F}^r$ -/

/-- Dropping the first coordinate preserves membership in `FundamentalDomain`. -/
theorem tailOmega_mem_fundamentalDomain {r : ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) : tailOmega ω ∈ FundamentalDomain F (r - 1) :=
  ⟨hω.1.comp_injective (tailIdx_injective r),
    fun _ _ hij ↦ hω.2 (Fin.le_def.mpr (by dsimp; omega))⟩

/-- Dropping the first coordinate maps `DistinguishedDomain F r k` to
`DistinguishedDomain F (r - 1) (tailVec k)`. -/
theorem tailOmega_mem_distinguishedDomain {r : ℕ} {k : Fin r → ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ DistinguishedDomain F r k) :
    tailOmega ω ∈ DistinguishedDomain F (r - 1) (tailVec k) :=
  ⟨hω.1.comp_injective (tailIdx_injective r), fun i ↦ hω.2 ⟨i.1 + 1, by omega⟩⟩

/-- Every nonzero element of the period lattice of $\omega \in \mathbf{F}^r$ has norm $\ge 1$. -/
theorem one_le_norm_of_mem_periodLattice_fundamentalDomain {r : ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) {x : InftyComplex F} (hx : x ∈ periodLattice ω.1)
    (hne : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨a, rfl⟩ := mem_periodLattice_iff.mp hx
  obtain ⟨i, hi⟩ : ∃ i : Fin r, a i ≠ 0 := by
    by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun i _ ↦ by simp [h i])
  have hterm := hω.1.norm_smul_le (fun j ↦ algebraMap F[X] (InftyField F) (a j)) i
  rw [← sum_poly_smul_eq] at hterm
  exact (by rw [one_mul] : (1 : ℝ) = 1 * 1).trans_le ((mul_le_mul (one_le_norm_poly hi)
    (one_le_norm_of_mem_fundamentalDomain hω i) zero_le_one (norm_nonneg _)).trans hterm)

/-- Every nonzero element of the tail period lattice $\Lambda_{\omega'}$ has norm $\ge 1$. -/
theorem one_le_norm_of_mem_periodLattice_tailOmega {r : ℕ} {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) {x : InftyComplex F}
    (hx : x ∈ periodLattice (tailOmega ω).1) (hne : x ≠ 0) : 1 ≤ ‖x‖ :=
  one_le_norm_of_mem_periodLattice_fundamentalDomain (tailOmega_mem_fundamentalDomain hω) hx hne

/-- For $\omega \in \mathbf{F}^r$ ($r > 0$), $c \in K_\infty$, and $y$ in the $K_\infty$-span of
`tailOmega ω`, $\|c \cdot \omega_0 + y\| = \max(\|c\| \|\omega_0\|, \|y\|)$. -/
theorem norm_smul_first_add_mem_span_tailOmega {r : ℕ} (hr : 0 < r) {ω : DrinfeldOmega F r}
    (hω : ω ∈ FundamentalDomain F r) (c : InftyField F) {y : InftyComplex F}
    (hy : y ∈ Submodule.span (InftyField F) (Set.range (tailOmega ω).1)) :
    ‖c • ω.1 (firstIdx hr) + y‖ = max (‖c‖ * ‖ω.1 (firstIdx hr)‖) ‖y‖ := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hy; obtain ⟨b, rfl⟩ := hy
  let a : Fin r → InftyField F := fun i ↦ if h : i.1 = 0 then c else b ⟨i.1 - 1, by omega⟩
  have hsplit : ∑ i : Fin r, a i • ω.1 i =
      c • ω.1 (firstIdx hr) + ∑ j : Fin (r - 1), b j • (tailOmega ω).1 j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (firstIdx hr)),
      show a (firstIdx hr) • ω.1 (firstIdx hr) = c • ω.1 (firstIdx hr) by simp [a, firstIdx]]
    congr 1; symm
    refine Finset.sum_nbij (fun j : Fin (r - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; simp [firstIdx] at this, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ tailIdx_injective r h) (fun i hi ↦ ?_) (fun _ _ ↦ by simp [a, tailOmega])
    have hi0 : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  rw [← hsplit, hω.1 a, (tailOmega_mem_fundamentalDomain hω).1 b, ← norm_smul_K,
    show (Finset.univ.sup fun i : Fin r ↦ ‖a i • ω.1 i‖₊) =
        max ‖c • ω.1 (firstIdx hr)‖₊
          (Finset.univ.sup fun j : Fin (r - 1) ↦ ‖b j • (tailOmega ω).1 j‖₊) by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le ?_ (Finset.sup_le fun j _ ↦ ?_))
      · by_cases hi : i.1 = 0
        · have hi' : i = firstIdx hr := Fin.ext hi; subst hi'; simp [a, firstIdx]
        · exact le_max_of_le_right (by
            have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
            simpa [a, hi, tailOmega, hidx] using Finset.le_sup
              (f := fun j : Fin (r - 1) ↦ ‖b j • (tailOmega ω).1 j‖₊)
              (Finset.mem_univ (⟨i.1 - 1, by omega⟩ : Fin (r - 1))))
      · simpa [a, firstIdx] using Finset.le_sup
          (f := fun i : Fin r ↦ ‖a i • ω.1 i‖₊) (Finset.mem_univ (firstIdx hr))
      · simpa [a, tailOmega] using Finset.le_sup (f := fun i : Fin r ↦ ‖a i • ω.1 i‖₊)
          (Finset.mem_univ (⟨j.1 + 1, by omega⟩ : Fin r)),
    NNReal.coe_max, coe_nnNorm]

/-- For $\omega \in \mathbf{F}^r$ ($r > 0$), $a \in F[X]$, and $x \in \Lambda_{\omega'}$,
$\|a \omega_0 - x\| = \max(\|a\| \|\omega_0\|, \|x\|)$. -/
theorem norm_poly_mul_first_sub_mem_periodLattice_tailOmega {r : ℕ} (hr : 0 < r)
    {ω : DrinfeldOmega F r} (hω : ω ∈ FundamentalDomain F r) (a : F[X])
    {x : InftyComplex F} (hx : x ∈ periodLattice (tailOmega ω).1) :
    ‖a • ω.1 (firstIdx hr) - x‖ =
      max (‖algebraMap F[X] (InftyField F) a‖ * ‖ω.1 (firstIdx hr)‖) ‖x‖ := by
  have h := norm_smul_first_add_mem_span_tailOmega hr hω (algebraMap F[X] (InftyField F) a)
    (mem_span_K_of_mem_span_poly (Submodule.neg_mem _ hx))
  rwa [norm_neg, ← sub_eq_add_neg, ← poly_smul_eq] at h

/-- For $\omega \in \mathbf{F}^r$ ($r > 0$) and $x \in \Lambda_{\omega'}$,
$\|\omega_0 - x\| = \max(\|\omega_0\|, \|x\|)$. -/
theorem norm_first_sub_mem_periodLattice_tailOmega {r : ℕ} (hr : 0 < r)
    {ω : DrinfeldOmega F r} (hω : ω ∈ FundamentalDomain F r)
    {x : InftyComplex F} (hx : x ∈ periodLattice (tailOmega ω).1) :
    ‖ω.1 (firstIdx hr) - x‖ = max ‖ω.1 (firstIdx hr)‖ ‖x‖ := by
  simpa using norm_poly_mul_first_sub_mem_periodLattice_tailOmega hr hω 1 hx

/-- Factor norm identity on $\mathbf{F}^r$: for $\omega \in \mathbf{F}^r$ ($r > 0$) and nonzero
$x \in \Lambda_{\omega'}$, $\|1 - \omega_0 / x\| = \max(1, \|\omega_0\| / \|x\|)$. -/
theorem norm_one_sub_first_div_mem_periodLattice_tailOmega {r : ℕ} (hr : 0 < r)
    {ω : DrinfeldOmega F r} (hω : ω ∈ FundamentalDomain F r)
    {x : InftyComplex F} (hx : x ∈ periodLattice (tailOmega ω).1) (hne : x ≠ 0) :
    ‖1 - ω.1 (firstIdx hr) / x‖ = max 1 (‖ω.1 (firstIdx hr)‖ / ‖x‖) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hne
  rw [show 1 - ω.1 (firstIdx hr) / x = -(ω.1 (firstIdx hr) - x) / x by field_simp [hne]; ring,
    norm_div, norm_neg, norm_first_sub_mem_periodLattice_tailOmega hr hω hx,
    ← max_div_div_right hx_pos.le, div_self hx_pos.ne', max_comm]

end FundamentalDomain

/-! ### 6. Non-Vacuity and Non-Tautology Witnesses over $\mathbb{F}_2$ -/

section Witnesses

private lemma isKInftyOrthogonal_algClosure_pair_zmod2 {α : AlgebraicClosure (ZMod 2)}
    (hα_ne : α ≠ 0)
    (hα_not_F2 : ∀ c : ZMod 2, α ≠ algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) c) :
    IsKInftyOrthogonal (F := ZMod 2) ![InftyComplex.algClosureEmbed (ZMod 2) α, 1] := fun a ↦ by
  let αC : InftyComplex (ZMod 2) := InftyComplex.algClosureEmbed (ZMod 2) α
  have hαC : ‖αC‖ = 1 := InftyComplex.norm_algClosureEmbed (ZMod 2) hα_ne
  rw [show (∑ i : Fin 2, a i • (![αC, 1] : Fin 2 → InftyComplex (ZMod 2)) i) =
      a 0 • αC + a 1 • (1 : InftyComplex (ZMod 2)) by simp [Fin.sum_univ_two],
    show ((Finset.univ.sup fun i : Fin 2 ↦
      ‖a i • (![αC, 1] : Fin 2 → InftyComplex (ZMod 2)) i‖₊ : ℝ≥0) : ℝ) = max ‖a 0‖ ‖a 1‖ by
      simp [Fin.univ_succ, Finset.sup_insert, norm_smul_K, hαC]]
  rcases lt_trichotomy ‖a 0‖ ‖a 1‖ with hlt | heq | hgt
  · rw [max_eq_right hlt.le, add_comm]
    simpa [norm_smul_K] using norm_add_eq_left_of_lt (InftyComplex.isNonarchimedean (ZMod 2))
      (by simpa [norm_smul_K, hαC] using hlt : ‖a 0 • αC‖ < ‖a 1 • (1 : InftyComplex (ZMod 2))‖)
  · by_cases ha0 : a 0 = 0
    · simp [ha0, norm_eq_zero.mp (by rw [← heq, ha0, norm_zero])]
    · rw [heq, max_self]
      let u : InftyField (ZMod 2) := (a 0)⁻¹ * a 1
      have hu : ‖u‖ = 1 := by
        rw [show u = (a 0)⁻¹ * a 1 from rfl, norm_mul, norm_inv, heq,
          inv_mul_cancel₀ (by rw [← heq]; exact (norm_pos_iff.mpr ha0).ne')]
      obtain ⟨p, hp, _⟩ := InftyField.existsUnique_polynomial_add_norm_lt_one (ZMod 2) u
      have hp0 : p.natDegree = 0 := by
        by_contra hpos
        have h1 : (1 : ℝ) < ‖algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p‖ := by
          rw [InftyField.norm_polynomial (ZMod 2) (fun h0 ↦ hpos (by simp [h0]))]
          exact one_lt_pow₀ (by norm_num) hpos
        have h2 : ‖algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p‖ ≤ 1 := by
          rw [show algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p =
            u + -(u - algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p) by ring]
          exact (InftyField.isNonarchimedean (ZMod 2) _ _).trans
            (max_le hu.le (by rw [norm_neg]; exact hp.le))
        linarith
      let c : ZMod 2 := p.coeff 0
      have hdiff : ‖αC + algebraMap (ZMod 2) (InftyComplex (ZMod 2)) c‖ = 1 := by
        rw [show αC + algebraMap (ZMod 2) (InftyComplex (ZMod 2)) c =
            InftyComplex.algClosureEmbed (ZMod 2)
              (α + algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) c) by
          rw [map_add, AlgHom.commutes]]
        exact InftyComplex.norm_algClosureEmbed (ZMod 2) fun h0 ↦
          hα_not_F2 (-c) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0)
      have hαu : ‖αC + algebraMap (InftyField (ZMod 2)) (InftyComplex (ZMod 2)) u‖ = 1 := by
        rw [show αC + algebraMap (InftyField (ZMod 2)) (InftyComplex (ZMod 2)) u =
            (αC + algebraMap (ZMod 2) (InftyComplex (ZMod 2)) c) +
              algebraMap (InftyField (ZMod 2)) (InftyComplex (ZMod 2))
                (u - algebraMap (ZMod 2) (InftyField (ZMod 2)) c) by
            rw [map_sub, ← IsScalarTower.algebraMap_apply (ZMod 2) (InftyField (ZMod 2))
              (InftyComplex (ZMod 2))]; ring,
          norm_add_eq_left_of_lt (InftyComplex.isNonarchimedean (ZMod 2)) (by
            rw [InftyComplex.norm_algebraMap_inftyField, hdiff,
              show algebraMap (ZMod 2) (InftyField (ZMod 2)) c =
                algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) p by
              rw [IsScalarTower.algebraMap_apply (ZMod 2) (ZMod 2)[X] (InftyField (ZMod 2))]
              exact congrArg _ (Polynomial.eq_C_of_natDegree_eq_zero hp0).symm]; exact hp), hdiff]
      rw [show a 0 • αC + a 1 • (1 : InftyComplex (ZMod 2)) =
            a 0 • (αC + algebraMap (InftyField (ZMod 2)) (InftyComplex (ZMod 2)) u) by
          rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_one, mul_add]
          congr 1; simp only [u, map_mul, map_inv₀]
          have ha0C := (map_ne_zero_iff (algebraMap (InftyField (ZMod 2)) (InftyComplex (ZMod 2)))
            (RingHom.injective _)).mpr ha0
          field_simp [ha0C], norm_smul_K, hαu, mul_one, heq]
  · rw [max_eq_left hgt.le]
    simpa [norm_smul_K, hαC] using norm_add_eq_left_of_lt (InftyComplex.isNonarchimedean (ZMod 2))
      (by simpa [norm_smul_K, hαC] using hgt : ‖a 1 • (1 : InftyComplex (ZMod 2))‖ < ‖a 0 • αC‖)

/-- Over $\mathbb{F}_2$, a root $\alpha \in \overline{\mathbb{F}_2}$ of $Y^2 + Y + 1$ embedded
into $C_\infty(\mathbb{F}_2)$ gives `ω = ![T * α, 1]` in `DistinguishedDomain (ZMod 2) 2 ![1, 0]`
and `FundamentalDomain (ZMod 2) 2`. -/
theorem witness_distinguishedDomain_zmod2 :
    ∃ ω : DrinfeldOmega (ZMod 2) 2,
      ω ∈ DistinguishedDomain (ZMod 2) 2 ![1, 0] ∧ ω ∈ FundamentalDomain (ZMod 2) 2 := by
  let f : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hf_deg : f.degree = (2 : ℕ) := by
    have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).degree < (2 : ℕ) := (Polynomial.degree_add_le _ _
      ).trans_lt (by rw [Polynomial.degree_X, Polynomial.degree_one]; decide)
    rw [show f = Polynomial.X ^ 2 + (Polynomial.X + 1) by ring,
      Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root
    (f.map (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))))
    (by rw [Polynomial.degree_map_eq_of_injective (RingHom.injective _), hf_deg]; decide)
  have hα_eq : α ^ 2 + α + 1 = 0 := by simpa [f] using hα_root
  have hα_ne : α ≠ 0 := by rintro rfl; simp at hα_eq
  have horth_base := isKInftyOrthogonal_algClosure_pair_zmod2 hα_ne fun c hc ↦ by
    have hc_eq : c ^ 2 + c + 1 = 0 := RingHom.injective
      (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) (by simpa [hc] using hα_eq)
    fin_cases c <;> revert hc_eq <;> decide
  let αC : InftyComplex (ZMod 2) := InftyComplex.algClosureEmbed (ZMod 2) α
  have hαC : ‖αC‖ = 1 := InftyComplex.norm_algClosureEmbed (ZMod 2) hα_ne
  let T : InftyField (ZMod 2) := algebraMap (ZMod 2)[X] (InftyField (ZMod 2)) Polynomial.X
  have hT : ‖T‖ = 2 := by simp [T, InftyField.norm_polynomial (ZMod 2) Polynomial.X_ne_zero]
  let v : Fin 2 → InftyComplex (ZMod 2) := ![T • αC, 1]
  have hv_orth : IsKInftyOrthogonal v := fun a ↦ by
    let a' : Fin 2 → InftyField (ZMod 2) := ![a 0 * T, a 1]
    rw [show (∑ i : Fin 2, a i • v i) =
        ∑ i : Fin 2, a' i • (![αC, 1] : Fin 2 → InftyComplex (ZMod 2)) i by
      simp [Fin.sum_univ_two, v, a', mul_smul], horth_base a',
      show (Finset.univ.sup fun i : Fin 2 ↦
          ‖a' i • (![αC, 1] : Fin 2 → InftyComplex (ZMod 2)) i‖₊) =
        Finset.univ.sup fun i : Fin 2 ↦ ‖a i • v i‖₊ from
        Finset.sup_congr rfl fun i _ ↦ by fin_cases i <;> simp [v, a', mul_smul]]
  have hv_ne : ∀ i : Fin 2, v i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact fun h0 ↦ by have : ‖v 0‖ = 0 := by simpa using congrArg norm h0
                        simp [v, norm_smul_K, hT, hαC] at this
    · simp [v]
  let ω : DrinfeldOmega (ZMod 2) 2 := ⟨v, hv_orth.linearIndependent hv_ne, fun _ ↦ rfl⟩
  have hdist : ω ∈ DistinguishedDomain (ZMod 2) 2 ![1, 0] :=
    ⟨hv_orth, fun i ↦ by fin_cases i <;> simp [ω, v, norm_smul_K, hT, hαC]⟩
  exact ⟨ω, hdist, distinguishedDomain_subset_fundamentalDomain
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun _ ↦ rfl⟩ hdist⟩

/-- Non-tautology witness: `![1, 1]` over $\mathbb{F}_2$ is not $K_\infty$-orthogonal. -/
theorem witness_not_isKInftyOrthogonal_zmod2 :
    ¬ IsKInftyOrthogonal (F := ZMod 2) (![1, 1] : Fin 2 → InftyComplex (ZMod 2)) := fun h ↦ by
  have h1 := h ![1, 1]
  have hsum : (∑ i : Fin 2, (![1, 1] : Fin 2 → InftyField (ZMod 2)) i •
      (![1, 1] : Fin 2 → InftyComplex (ZMod 2)) i) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    rw [← two_mul, mul_one]; exact_mod_cast CharP.cast_eq_zero (InftyComplex (ZMod 2)) 2
  have hge : (1 : ℝ) ≤ ((Finset.univ.sup fun i : Fin 2 ↦
      ‖(![1, 1] : Fin 2 → InftyField (ZMod 2)) i •
        (![1, 1] : Fin 2 → InftyComplex (ZMod 2)) i‖₊ : ℝ≥0) : ℝ) := by
    simpa only [Matrix.cons_val_zero, one_smul, nnNorm_one, NNReal.coe_one] using
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : Fin 2 ↦
        ‖(![1, 1] : Fin 2 → InftyField (ZMod 2)) i •
          (![1, 1] : Fin 2 → InftyComplex (ZMod 2)) i‖₊) (Finset.mem_univ (0 : Fin 2)))
  rw [hsum, norm_zero] at h1; linarith

end Witnesses

end DrinfeldModular
