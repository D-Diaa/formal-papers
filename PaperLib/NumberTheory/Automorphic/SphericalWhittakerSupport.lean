module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.BlockSucc
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

import Mathlib.Algebra.Module.Injective
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing

/-!
# Spherical Whittaker Support Theory and Effective Dominant Coweights

Formalizes the local unramified Whittaker support theory of Casselman–Shalika (1980, Lemma 5.1)
and Jacquet–Piatetski-Shapiro–Shalika (1983, §2) on $\mathrm{GL}_n(K)$ over a nonarchimedean local
field $K$: generic unipotent characters `Automorphic.WhittakerSupport.genericUnipotentChar`,
conductor-zero characters `Automorphic.WhittakerSupport.HasConductorZero` with $\mathbb{C}^\times$
witnesses on $K$ and $\mathbb{Q}_p$, spherical Whittaker functions
`Automorphic.WhittakerSupport.IsSphericalWhittaker`, Casselman–Shalika non-dominant vanishing
`Automorphic.WhittakerSupport.sphericalWhittaker_eq_zero_of_not_antitone`, mirabolic and JPSS
Schwartz-cutoff effective dominant support (`TauCeti.DominantWeight.IsPolynomial`), the identity
Iwasawa-cell Whittaker vector `Automorphic.WhittakerSupport.unitCellWhittaker`, and sharpness
counterexamples.
-/

@[expose] public section

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField
open scoped Matrix

namespace Automorphic.WhittakerSupport

/-! ### 1. Unipotent Subgroups, Torus Elements, and Integral Maximal Compact Subgroups -/

/-- Upper unitriangular unipotent subgroup $N_n(K) \le \mathrm{GL}_n(K)$. -/
def upperUnipotentSubgroup (K : Type*) [Ring K] (n : ℕ) : Subgroup (GL (Fin n) K) :=
  TauCeti.upperUnitriangularGroup (Fin n) K

/-- Membership in `upperUnipotentSubgroup K n` is upper unitriangularity of the matrix. -/
@[scoped simp]
theorem mem_upperUnipotentSubgroup_iff {K : Type*} [Ring K] {n : ℕ} {g : GL (Fin n) K} :
    g ∈ upperUnipotentSubgroup K n ↔ (g : Matrix (Fin n) (Fin n) K).IsUpperUnitriangular :=
  TauCeti.UpperUnitriangularGroup.mem_iff

/-- Elementary positive-root unipotent matrix $u_{i,j}(x) = I_n + x E_{i,j} \in \mathrm{GL}_n(K)$
for $i < j$. -/
def rootUnipotent {K : Type*} [Ring K] {n : ℕ} (i j : Fin n) (hij : i < j) (x : K) :
    GL (Fin n) K :=
  TauCeti.transvectionUnit hij.ne x

/-- Underlying matrix of an elementary positive-root unipotent element. -/
@[scoped simp]
theorem coe_rootUnipotent {K : Type*} [Ring K] {n : ℕ} (i j : Fin n) (hij : i < j) (x : K) :
    (rootUnipotent i j hij x : Matrix (Fin n) (Fin n) K) = 1 + Matrix.single i j x :=
  TauCeti.coe_transvectionUnit_eq_one_add_single hij.ne x

/-- The root unipotent element of parameter zero is the identity. -/
@[simp]
theorem rootUnipotent_zero {K : Type*} [Ring K] {n : ℕ} (i j : Fin n) (hij : i < j) :
    rootUnipotent i j hij (0 : K) = 1 := TauCeti.transvectionUnit_zero hij.ne

/-- One-parameter additivity of elementary root unipotents. -/
theorem rootUnipotent_add {K : Type*} [Ring K] {n : ℕ} (i j : Fin n) (hij : i < j) (x y : K) :
    rootUnipotent i j hij (x + y) = rootUnipotent i j hij x * rootUnipotent i j hij y :=
  TauCeti.transvectionUnit_add hij.ne x y

/-- Inversion of an elementary root unipotent negates its additive parameter. -/
@[scoped simp]
theorem rootUnipotent_inv {K : Type*} [Ring K] {n : ℕ} (i j : Fin n) (hij : i < j) (x : K) :
    (rootUnipotent i j hij x)⁻¹ = rootUnipotent i j hij (-x) :=
  TauCeti.transvectionUnit_inv hij.ne x

/-- Every positive-root unipotent $u_{i,j}(x)$ ($i < j$) belongs to $N_n(K)$. -/
theorem rootUnipotent_mem_upperUnipotentSubgroup {K : Type*} [Ring K] {n : ℕ}
    (i j : Fin n) (hij : i < j) (x : K) :
    rootUnipotent i j hij x ∈ upperUnipotentSubgroup K n := by
  rw [mem_upperUnipotentSubgroup_iff, coe_rootUnipotent, Matrix.isUpperUnitriangular_def]
  refine ⟨?_, ?_⟩
  · intro a b hba
    have hab : a ≠ b := hba.ne'
    have hij_ne : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hij hba
    simp [Matrix.add_apply, hab, hij_ne]
  · intro a
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ↓reduceIte]
    split_ifs with h
    · exfalso
      exact hij.ne (h.1.trans h.2.symm)
    · exact add_zero 1

/-- Diagonal split torus homomorphism $(K^\times)^n \to \mathrm{GL}_n(K)$. -/
def diagTorus {K : Type*} [Semiring K] {n : ℕ} : (Fin n → Kˣ) →* GL (Fin n) K := TauCeti.diagGL

/-- Matrix underlying `diagTorus t`. -/
@[scoped simp]
theorem coe_diagTorus {K : Type*} [Semiring K] {n : ℕ} (t : Fin n → Kˣ) :
    (diagTorus t : Matrix (Fin n) (Fin n) K) = Matrix.diagonal fun i => (t i : K) :=
  TauCeti.diagGL_coe t

/-- Entrywise formula for `diagTorus t`. -/
@[scoped simp]
theorem diagTorus_apply {K : Type*} [Semiring K] {n : ℕ} (t : Fin n → Kˣ) (i j : Fin n) :
    (diagTorus t : Matrix (Fin n) (Fin n) K) i j = if i = j then (t i : K) else 0 :=
  TauCeti.diagGL_apply t i j

/-- Injectivity of `diagTorus`. -/
theorem diagTorus_injective {K : Type*} [Semiring K] {n : ℕ} :
    Function.Injective (diagTorus (K := K) (n := n)) := TauCeti.diagGL_injective

/-- Maximal compact open integral subgroup $\mathrm{GL}_n(\mathcal{O}_K) \le \mathrm{GL}_n(K)$,
defined as the range of $\mathrm{GL}_n(\mathcal{O}_K) \to \mathrm{GL}_n(K)$. -/
def integralGL (K : Type*) [Field K] [ValuativeRel K] (n : ℕ) : Subgroup (GL (Fin n) K) :=
  (Matrix.GeneralLinearGroup.map 𝒪[K].subtype).range

/-- An element $g \in \mathrm{GL}_n(K)$ belongs to $\mathrm{GL}_n(\mathcal{O}_K)$ if and only if
both $g$ and $g^{-1}$ have all matrix entries in $\mathcal{O}_K$. -/
theorem mem_integralGL_iff_entries {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {g : GL (Fin n) K} :
    g ∈ integralGL K n ↔
      (∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K]) ∧
        (∀ i j, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j ∈ 𝒪[K]) := by
  constructor
  · rintro ⟨k₀, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
      exact (k₀ i j).2
    · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
      exact ((k₀⁻¹ : GL (Fin n) 𝒪[K]) i j).2
  · rintro ⟨hg, hginv⟩
    let M : Matrix (Fin n) (Fin n) 𝒪[K] := fun i j => ⟨g i j, hg i j⟩
    let N : Matrix (Fin n) (Fin n) 𝒪[K] := fun i j => ⟨(g⁻¹ : GL (Fin n) K) i j, hginv i j⟩
    have hM_map : 𝒪[K].subtype.mapMatrix M = (g : Matrix (Fin n) (Fin n) K) := rfl
    have hN_map : 𝒪[K].subtype.mapMatrix N =
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl
    have hMN : M * N = 1 := by
      apply Matrix.map_injective Subtype.val_injective (f := 𝒪[K].subtype)
      dsimp only
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_one,
        hM_map, hN_map, Units.mul_inv]
    have hNM : N * M = 1 := by
      apply Matrix.map_injective Subtype.val_injective (f := 𝒪[K].subtype)
      dsimp only
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_mul, map_one,
        hN_map, hM_map, Units.inv_mul]
    refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
    apply Units.ext
    ext i j
    rfl

/-- An elementary positive-root unipotent $u_{i,j}(x)$ lies in $\mathrm{GL}_n(\mathcal{O}_K)$ if
and only if $x \in \mathcal{O}_K$. -/
@[scoped simp]
theorem rootUnipotent_mem_integralGL_iff {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    (i j : Fin n) (hij : i < j) (x : K) :
    rootUnipotent i j hij x ∈ integralGL K n ↔ x ∈ 𝒪[K] := by
  constructor
  · intro hx
    have hentries := (mem_integralGL_iff_entries.mp hx).1 i j
    rw [coe_rootUnipotent, Matrix.add_apply, Matrix.one_apply_ne hij.ne,
      Matrix.single_apply_same, zero_add] at hentries
    exact hentries
  · intro hx
    let k₀ : GL (Fin n) 𝒪[K] := TauCeti.transvectionUnit hij.ne (⟨x, hx⟩ : 𝒪[K])
    refine ⟨k₀, ?_⟩
    apply Units.ext
    ext a b
    simp [k₀, rootUnipotent, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.single_apply]

/-! ### 2. Superdiagonal Additivity and Generic Unipotent Characters -/

/-- Row index $i \in \{0, \dots, n - 2\}$ of the $i$-th simple superdiagonal entry in `Fin n`. -/
def superdiagRow {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩

/-- Column index $i + 1 \in \{1, \dots, n - 1\}$ of the $i$-th simple superdiagonal entry. -/
def superdiagCol {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by omega⟩

/-- Each simple superdiagonal pair `(superdiagRow i, superdiagCol i)` lies strictly above the
main diagonal. -/
theorem superdiagRow_lt_superdiagCol {n : ℕ} (i : Fin (n - 1)) :
    superdiagRow i < superdiagCol i := by
  change i.1 < i.1 + 1
  omega

/-- Adjacent superdiagonal entries are additive on the upper unitriangular subgroup $N_n(K)$:
for $u, v \in N_n(K)$ and $s = r + 1$, $(u v)_{r, s} = u_{r, s} + v_{r, s}$. -/
theorem upperUnipotent_mul_apply_adjacent {K : Type*} [Ring K] {n : ℕ}
    (u v : upperUnipotentSubgroup K n) {r s : Fin n} (hrs : s.1 = r.1 + 1) :
    (((u * v : upperUnipotentSubgroup K n).1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s =
      ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s +
        ((v.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s := by
  have hu := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular u
  have hv := TauCeti.UpperUnitriangularGroup.isUpperUnitriangular v
  have hne : r ≠ s := by
    intro h
    have hval := congrArg Fin.val h
    omega
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase r).erase s,
      ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r k *
        ((v.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k s = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hks : k ≠ s := (Finset.mem_erase.mp hk).1
    have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hk_cases : k < r ∨ s < k := by
      have hkr_val : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
      have hks_val : k.1 ≠ s.1 := fun h => hks (Fin.ext h)
      rcases lt_or_gt_of_ne hkr_val with hlt | hgt
      · exact Or.inl hlt
      · apply Or.inr
        change s.1 < k.1
        omega
    rcases hk_cases with hlt | hgt
    · rw [hu.isUpperTriangular hlt, zero_mul]
    · rw [hv.isUpperTriangular hgt, mul_zero]
  rw [hrest, add_zero, hu.apply_diag r, hv.apply_diag s, one_mul, mul_one, add_comm]

/-- Generic unipotent character $\psi_N : N_n(K) \to R^\times$ induced by an additive character
$\psi : K \to R^\times$, sending $u \in N_n(K)$ to $\prod_{i=0}^{n-2} \psi(u_{i, i+1})$. -/
def genericUnipotentChar {K : Type*} [CommRing K] {n : ℕ} {R : Type*} [CommRing R]
    (ψ : Multiplicative K →* Rˣ) : upperUnipotentSubgroup K n →* Rˣ where
  toFun u := ∏ i : Fin (n - 1),
    ψ (Multiplicative.ofAdd
      (((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (superdiagRow i) (superdiagCol i)))
  map_one' := by
    apply Finset.prod_eq_one
    intro i _
    have hne : superdiagRow i ≠ superdiagCol i := (superdiagRow_lt_superdiagCol i).ne
    simp [hne]
  map_mul' u v := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hadj : (superdiagCol i).1 = (superdiagRow i).1 + 1 := rfl
    rw [upperUnipotent_mul_apply_adjacent u v hadj, ofAdd_add, map_mul]

/-- Explicit product formula for `genericUnipotentChar ψ u`. -/
theorem genericUnipotentChar_apply {K : Type*} [CommRing K] {n : ℕ} {R : Type*} [CommRing R]
    (ψ : Multiplicative K →* Rˣ) (u : upperUnipotentSubgroup K n) :
    genericUnipotentChar ψ u = ∏ i : Fin (n - 1),
      ψ (Multiplicative.ofAdd
        (((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) (superdiagRow i) (superdiagCol i))) :=
  rfl

/-- The trivial additive character induces the trivial unipotent character on $N_n(K)$. -/
@[scoped simp]
theorem genericUnipotentChar_one_char {K : Type*} [CommRing K] {n : ℕ} {R : Type*} [CommRing R]
    (u : upperUnipotentSubgroup K n) :
    genericUnipotentChar (1 : Multiplicative K →* Rˣ) u = 1 := by
  simp [genericUnipotentChar_apply]

/-- On an adjacent simple-root unipotent $u_{i, i+1}(x)$, `genericUnipotentChar ψ` evaluates to
$\psi(x)$. -/
@[scoped simp]
theorem genericUnipotentChar_rootUnipotent_adjacent {K : Type*} [CommRing K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) (i : Fin (n - 1)) (x : K) :
    genericUnipotentChar ψ
      ⟨rootUnipotent (superdiagRow i) (superdiagCol i) (superdiagRow_lt_superdiagCol i) x,
        rootUnipotent_mem_upperUnipotentSubgroup _ _ _ x⟩ =
      ψ (Multiplicative.ofAdd x) := by
  rw [genericUnipotentChar_apply]
  rw [Finset.prod_eq_single i]
  · simp [(superdiagRow_lt_superdiagCol i).ne]
  · intro j _ hji
    have hrow : superdiagRow i ≠ superdiagRow j := by
      intro h
      have hval : (superdiagRow i).1 = (superdiagRow j).1 := congrArg Fin.val h
      exact hji (Fin.ext hval.symm)
    rw [coe_rootUnipotent, Matrix.add_apply,
      Matrix.one_apply_ne (superdiagRow_lt_superdiagCol j).ne, zero_add,
      Matrix.single_apply_of_row_ne hrow, ofAdd_zero, map_one]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- On a non-simple positive-root unipotent $u_{r, s}(x)$ with $r + 1 < s$,
`genericUnipotentChar ψ` is trivial. -/
theorem genericUnipotentChar_rootUnipotent_of_gt {K : Type*} [CommRing K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) {r s : Fin n} (hrs : r < s)
    (hns : r.1 + 1 < s.1) (x : K) :
    genericUnipotentChar ψ
      ⟨rootUnipotent r s hrs x, rootUnipotent_mem_upperUnipotentSubgroup r s hrs x⟩ = 1 := by
  rw [genericUnipotentChar_apply]
  apply Finset.prod_eq_one
  intro i _
  have hne_pair : ¬ (r = superdiagRow i ∧ s = superdiagCol i) := by
    rintro ⟨hr, hs⟩
    have hr' : r.1 = i.1 := congrArg Fin.val hr
    have hs' : s.1 = i.1 + 1 := congrArg Fin.val hs
    omega
  rw [coe_rootUnipotent, Matrix.add_apply,
    Matrix.one_apply_ne (superdiagRow_lt_superdiagCol i).ne, zero_add, Matrix.single_apply]
  split_ifs
  simp

/-- If $\psi$ vanishes on $\mathcal{O}_K$, then `genericUnipotentChar ψ` vanishes on the integral
intersection $N_n(K) \cap \mathrm{GL}_n(\mathcal{O}_K)$. -/
theorem genericUnipotentChar_eq_one_of_mem_integralGL {K : Type*} [Field K] [ValuativeRel K]
    {n : ℕ} {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ}
    (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    {u : upperUnipotentSubgroup K n} (hu : u.1 ∈ integralGL K n) :
    genericUnipotentChar ψ u = 1 := by
  rw [genericUnipotentChar_apply]
  apply Finset.prod_eq_one
  intro i _
  exact hψ _ ((mem_integralGL_iff_entries.mp hu).1 (superdiagRow i) (superdiagCol i))

/-! ### 3. Conductor-Zero Additive Characters and Unconditional Local-Field Witnesses -/

/-- An additive character $\psi : K \to R^\times$ on a nonarchimedean local field $K$ has
**conductor zero** (is unramified of level $\mathcal{O}_K$) if it is trivial on $\mathcal{O}_K$ and
nontrivial on $\varpi^{-1}\mathcal{O}_K$ for every uniformizer $\varpi \in K^\times$. -/
def HasConductorZero (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    (ψ : Multiplicative K →* Rˣ) : Prop :=
  (∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1) ∧
    (∀ ϖ : Kˣ, TauCeti.IsUniformizer K ϖ →
      ∃ u : 𝒪[K], ψ (Multiplicative.ofAdd (((ϖ⁻¹ : Kˣ) : K) * (u : K))) ≠ 1)

/-- Definitional unfolding of `HasConductorZero`. -/
theorem hasConductorZero_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) :
    HasConductorZero K ψ ↔ (∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1) ∧
      ∀ ϖ : Kˣ, TauCeti.IsUniformizer K ϖ →
        ∃ u : 𝒪[K], ψ (Multiplicative.ofAdd (((ϖ⁻¹ : Kˣ) : K) * (u : K))) ≠ 1 := Iff.rfl

/-- Triviality of a conductor-zero additive character on $\mathcal{O}_K$. -/
theorem HasConductorZero.map_ofAdd_mem_integer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ) {x : K} (hx : x ∈ 𝒪[K]) :
    ψ (Multiplicative.ofAdd x) = 1 := hψ.1 x hx

/-- Nontriviality of a conductor-zero additive character on $\varpi^{-1}\mathcal{O}_K$. -/
theorem HasConductorZero.exists_unit_inv_uniformizer_ne_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ) {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) :
    ∃ u : 𝒪[K], ψ (Multiplicative.ofAdd (((ϖ⁻¹ : Kˣ) : K) * (u : K))) ≠ 1 := hψ.2 ϖ hϖ

/-- Every conductor-zero additive character on a nonarchimedean local field is nontrivial. -/
theorem HasConductorZero.ne_one {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ}
    (hψ : HasConductorZero K ψ) : ψ ≠ 1 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer K
  obtain ⟨u, hu⟩ := hψ.exists_unit_inv_uniformizer_ne_one hϖ
  exact fun h1 => hu (by rw [h1, MonoidHom.one_apply])

/-- Multiplicative rescaling `(c • ψ)(x) = ψ(c x)` of an additive character by $c \in K^\times$. -/
def unitScaleAddChar {K : Type*} [CommRing K] {R : Type*} [CommRing R] (c : Kˣ)
    (ψ : Multiplicative K →* Rˣ) : Multiplicative K →* Rˣ where
  toFun z := ψ (Multiplicative.ofAdd ((c : K) * z.toAdd))
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, mul_add, ofAdd_add, map_mul]

/-- Evaluation of `unitScaleAddChar c ψ` on `Multiplicative.ofAdd x`. -/
@[scoped simp]
theorem unitScaleAddChar_ofAdd {K : Type*} [CommRing K] {R : Type*} [CommRing R] (c : Kˣ)
    (ψ : Multiplicative K →* Rˣ) (x : K) :
    unitScaleAddChar c ψ (Multiplicative.ofAdd x) = ψ (Multiplicative.ofAdd ((c : K) * x)) := rfl

/-- Pointwise inversion preserves the conductor-zero property. -/
theorem HasConductorZero.inv {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ}
    (hψ : HasConductorZero K ψ) : HasConductorZero K (invMonoidHom.comp ψ) := by
  refine ⟨fun x hx => ?_, fun ϖ hϖ => ?_⟩
  · simp [hψ.map_ofAdd_mem_integer hx]
  · obtain ⟨u, hu⟩ := hψ.exists_unit_inv_uniformizer_ne_one hϖ
    refine ⟨u, ?_⟩
    simpa [inv_eq_one] using hu

/-- Scaling an additive character by an integral unit $u \in \mathcal{O}_K^\times$ preserves
`HasConductorZero`. -/
theorem HasConductorZero.unitScale_integer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R]
    {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ) (u : 𝒪[K]ˣ) :
    HasConductorZero K (unitScaleAddChar (Units.map 𝒪[K].subtype.toMonoidHom u) ψ) := by
  refine ⟨fun x hx => ?_, fun ϖ hϖ => ?_⟩
  · rw [unitScaleAddChar_ofAdd]
    exact hψ.map_ofAdd_mem_integer (𝒪[K].mul_mem (u : 𝒪[K]).2 hx)
  · obtain ⟨v, hv⟩ := hψ.exists_unit_inv_uniformizer_ne_one hϖ
    refine ⟨((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * v, ?_⟩
    rw [unitScaleAddChar_ofAdd]
    have hcancel :
        ((Units.map 𝒪[K].subtype.toMonoidHom u : Kˣ) : K) *
            (((ϖ⁻¹ : Kˣ) : K) * ((((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * v : 𝒪[K]) : K)) =
          ((ϖ⁻¹ : Kˣ) : K) * (v : K) := by
      have huinv : ((u : 𝒪[K]) : K) * (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = 1 := by
        have h := congrArg (fun z : 𝒪[K] => (z : K)) (Units.mul_inv u)
        simpa only [Subring.coe_mul, Subring.coe_one] using h
      calc
        ((u : 𝒪[K]) : K) * (((ϖ⁻¹ : Kˣ) : K) * ((((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) * (v : K)))
            = ((ϖ⁻¹ : Kˣ) : K) * (((u : 𝒪[K]) : K) * (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K)) * (v : K) := by
              ring
        _ = ((ϖ⁻¹ : Kˣ) : K) * (v : K) := by rw [huinv, mul_one]
    rw [hcancel]
    exact hv

private def zmultiplesHomOfAnnihilator {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (y₀ : A) (c : B) (hann : ∀ k : ℤ, k • y₀ = 0 → k • c = 0) :
    AddSubgroup.zmultiples y₀ →+ B :=
  have hwd : ∀ (s : AddSubgroup.zmultiples y₀) (k : ℤ), k • y₀ = s.1 →
      (Classical.choose (AddSubgroup.mem_zmultiples_iff.mp s.2)) • c = k • c := by
    intro s k hk
    set k₀ := Classical.choose (AddSubgroup.mem_zmultiples_iff.mp s.2)
    have hk₀ : k₀ • y₀ = s.1 :=
      Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp s.2)
    have hsub : (k₀ - k) • y₀ = 0 := by
      rw [sub_zsmul, hk₀, hk]
      exact add_neg_cancel s.1
    have hsub_c : (k₀ - k) • c = 0 := hann (k₀ - k) hsub
    rw [sub_zsmul] at hsub_c
    exact add_neg_eq_zero.mp hsub_c
  { toFun := fun s => (Classical.choose (AddSubgroup.mem_zmultiples_iff.mp s.2)) • c
    map_zero' := by
      simpa using hwd 0 0 (zero_zsmul y₀)
    map_add' := fun s₁ s₂ => by
      set k₁ := Classical.choose (AddSubgroup.mem_zmultiples_iff.mp s₁.2)
      set k₂ := Classical.choose (AddSubgroup.mem_zmultiples_iff.mp s₂.2)
      have hk₁ : k₁ • y₀ = s₁.1 :=
        Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp s₁.2)
      have hk₂ : k₂ • y₀ = s₂.1 :=
        Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp s₂.2)
      have h12 : (k₁ + k₂) • y₀ = (s₁ + s₂).1 := by
        rw [add_zsmul, hk₁, hk₂, AddSubgroup.coe_add]
      rw [hwd (s₁ + s₂) (k₁ + k₂) h12, add_zsmul] }

private theorem zmultiplesHomOfAnnihilator_gen {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (y₀ : A) (c : B) (hann : ∀ k : ℤ, k • y₀ = 0 → k • c = 0) :
    zmultiplesHomOfAnnihilator y₀ c hann ⟨y₀, AddSubgroup.mem_zmultiples y₀⟩ = c := by
  change (Classical.choose
    (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples y₀))) • c = c
  set k₀ := Classical.choose
    (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples y₀))
  have hk₀ : k₀ • y₀ = y₀ :=
    Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_zmultiples y₀))
  have hsub : (k₀ - 1) • y₀ = 0 := by
    rw [sub_zsmul, hk₀, one_zsmul]
    exact add_neg_cancel y₀
  have hsub_c : (k₀ - 1) • c = 0 := hann (k₀ - 1) hsub
  rw [sub_zsmul, one_zsmul] at hsub_c
  exact add_neg_eq_zero.mp hsub_c

private theorem exists_complex_char_ne_one {A : Type*} [AddCommGroup A] {y₀ : A}
    (hy₀ : y₀ ≠ 0) :
    ∃ χ : Multiplicative A →* ℂˣ, χ (Multiplicative.ofAdd y₀) ≠ 1 := by
  have hbaer : Module.Baer ℤ (AddCircle (1 : ℝ)) := by
    apply Module.Baer.of_surjective_smul
    intro r hr z
    exact ⟨DivisibleBy.div z r, DivisibleBy.div_cancel z hr⟩
  have hg₀_ex : ∃ g₀ : AddSubgroup.zmultiples y₀ →+ AddCircle (1 : ℝ),
      g₀ ⟨y₀, AddSubgroup.mem_zmultiples y₀⟩ ≠ 0 := by
    classical
    by_cases hfin : IsOfFinAddOrder y₀
    · set m : ℕ := addOrderOf y₀
      have hm_pos : 0 < m := hfin.addOrderOf_pos
      have hm_ne_one : m ≠ 1 := fun h1 => hy₀ (AddMonoid.addOrderOf_eq_one_iff.mp h1)
      set c : AddCircle (1 : ℝ) := ((1 / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))
      have hc_ord : addOrderOf c = m :=
        AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℝ) hm_pos
      have hc_ne : c ≠ 0 := fun hc0 => by
        rw [hc0, addOrderOf_zero] at hc_ord
        exact hm_ne_one hc_ord.symm
      have hmc : (m : ℤ) • c = 0 := by
        rw [natCast_zsmul]
        exact AddSubgroup.torsionBy.nsmul_iff.mp (AddCircle.coe_period_div_mem_torsionBy (1 : ℝ))
      have hann : ∀ k : ℤ, k • y₀ = 0 → k • c = 0 := by
        intro k hk
        obtain ⟨q, rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk
        rw [mul_comm, mul_zsmul, hmc, smul_zero]
      refine ⟨zmultiplesHomOfAnnihilator y₀ c hann, ?_⟩
      rw [zmultiplesHomOfAnnihilator_gen]
      exact hc_ne
    · set c : AddCircle (1 : ℝ) := ((1 / ((2 : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ))
      have hc_ord : addOrderOf c = 2 :=
        AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℝ) (n := 2) two_pos
      have hc_ne : c ≠ 0 := fun hc0 => by
        rw [hc0, addOrderOf_zero] at hc_ord
        omega
      have hann : ∀ k : ℤ, k • y₀ = 0 → k • c = 0 := by
        intro k hk
        have hk0 : k = 0 := by
          by_contra hne
          exact hfin (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hne, hk⟩)
        rw [hk0, zero_zsmul]
      refine ⟨zmultiplesHomOfAnnihilator y₀ c hann, ?_⟩
      rw [zmultiplesHomOfAnnihilator_gen]
      exact hc_ne
  obtain ⟨g₀, hg₀⟩ := hg₀_ex
  obtain ⟨g, hg⟩ :=
    hbaer.extension_property_addMonoidHom
      (AddSubgroup.zmultiples y₀).subtype Subtype.val_injective g₀
  let toCx : Multiplicative (AddCircle (1 : ℝ)) →* ℂˣ :=
    Circle.toUnits.comp AddCircle.toCircle_addChar.toMonoidHom
  refine ⟨toCx.comp g.toMultiplicative, ?_⟩
  have hgy : g y₀ = g₀ ⟨y₀, AddSubgroup.mem_zmultiples y₀⟩ :=
    DFunLike.congr_fun hg ⟨y₀, AddSubgroup.mem_zmultiples y₀⟩
  intro h1
  have hcirc : AddCircle.toCircle (g y₀) = 1 :=
    Subtype.ext (congrArg Units.val h1)
  rw [← AddCircle.toCircle_zero] at hcirc
  exact hg₀ (hgy ▸ AddCircle.injective_toCircle one_ne_zero hcirc)

/-- Every nonarchimedean local field $K$ admits a $\mathbb{C}^\times$-valued additive character
of conductor zero. -/
theorem exists_hasConductorZero_complex (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    ∃ ψ : Multiplicative K →* ℂˣ, HasConductorZero K ψ := by
  obtain ⟨ϖ₀, hϖ₀⟩ := TauCeti.exists_isUniformizer K
  have hnot_int : (((ϖ₀⁻¹ : Kˣ) : K)) ∉ 𝒪[K] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]
    rw [map_inv, (TauCeti.isUniformizer_def ϖ₀).mp hϖ₀, ← ofAdd_neg, toAdd_ofAdd]
    omega
  set y₀ : K ⧸ 𝒪[K].toAddSubgroup := QuotientAddGroup.mk' 𝒪[K].toAddSubgroup ((ϖ₀⁻¹ : Kˣ) : K)
  have hy₀ : y₀ ≠ 0 := by
    intro h0
    dsimp only [y₀] at h0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
    exact hnot_int h0
  obtain ⟨χ, hχ⟩ := exists_complex_char_ne_one hy₀
  let ψ : Multiplicative K →* ℂˣ :=
    χ.comp (QuotientAddGroup.mk' 𝒪[K].toAddSubgroup).toMultiplicative
  refine ⟨ψ, ⟨fun x hx => ?_, fun ϖ hϖ => ?_⟩⟩
  · have hmk : QuotientAddGroup.mk' 𝒪[K].toAddSubgroup x = 0 := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact hx
    change χ (Multiplicative.ofAdd (QuotientAddGroup.mk' 𝒪[K].toAddSubgroup x)) = 1
    rw [hmk, ofAdd_zero, map_one]
  · have hu_int : ((ϖ * ϖ₀⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
      rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_inv,
        (TauCeti.isUniformizer_def ϖ).mp hϖ, (TauCeti.isUniformizer_def ϖ₀).mp hϖ₀,
        ← ofAdd_neg, ← ofAdd_add, toAdd_ofAdd]
      omega
    refine ⟨⟨((ϖ * ϖ₀⁻¹ : Kˣ) : K), hu_int⟩, ?_⟩
    have hmul : (((ϖ⁻¹ : Kˣ) : K) * ((ϖ * ϖ₀⁻¹ : Kˣ) : K)) = ((ϖ₀⁻¹ : Kˣ) : K) := by
      rw [← Units.val_mul, inv_mul_cancel_left]
    change χ (Multiplicative.ofAdd
      (QuotientAddGroup.mk' 𝒪[K].toAddSubgroup (((ϖ⁻¹ : Kˣ) : K) * ((ϖ * ϖ₀⁻¹ : Kˣ) : K)))) ≠ 1
    rw [hmul]
    exact hχ

/-- Canonical $\mathbb{C}^\times$-valued conductor-zero additive character on a nonarchimedean
local field $K$, built by Baer extension on $K / \mathcal{O}_K$ into $\mathbb{R}/\mathbb{Z}$. -/
def canonicalConductorZeroChar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Multiplicative K →* ℂˣ :=
  Classical.choose (exists_hasConductorZero_complex K)

/-- `canonicalConductorZeroChar K` has conductor zero on every nonarchimedean local field $K$. -/
theorem hasConductorZero_canonicalConductorZeroChar (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    HasConductorZero K (canonicalConductorZeroChar K) :=
  Classical.choose_spec (exists_hasConductorZero_complex K)

/-- `canonicalConductorZeroChar K` is nontrivial on every nonarchimedean local field $K$. -/
theorem canonicalConductorZeroChar_ne_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    canonicalConductorZeroChar K ≠ 1 :=
  (hasConductorZero_canonicalConductorZeroChar K).ne_one

/-- Concrete $\mathbb{C}^\times$-valued conductor-zero additive character on $\mathbb{Q}_p$. -/
def padicConductorZeroChar (p : ℕ) [Fact p.Prime] : Multiplicative ℚ_[p] →* ℂˣ :=
  canonicalConductorZeroChar ℚ_[p]

/-- `padicConductorZeroChar p` has conductor zero on $\mathbb{Q}_p$ for every prime $p$. -/
theorem hasConductorZero_padicConductorZeroChar (p : ℕ) [Fact p.Prime] :
    HasConductorZero ℚ_[p] (padicConductorZeroChar p) :=
  hasConductorZero_canonicalConductorZeroChar ℚ_[p]

/-- Pointwise inverse of `padicConductorZeroChar p` also has conductor zero on $\mathbb{Q}_p$. -/
theorem hasConductorZero_inv_padicConductorZeroChar (p : ℕ) [Fact p.Prime] :
    HasConductorZero ℚ_[p] (invMonoidHom.comp (padicConductorZeroChar p)) :=
  (hasConductorZero_padicConductorZeroChar p).inv

/-! ### 4. Spherical Whittaker Functions and Casselman–Shalika Lemma 5.1 -/

/-- A function $W : \mathrm{GL}_n(K) \to R$ is a **spherical Whittaker function** with respect to
an additive character $\psi : K \to R^\times$ if $W(u g) = \psi_N(u) W(g)$ for all $u \in N_n(K)$
and $W(g k) = W(g)$ for all $k \in \mathrm{GL}_n(\mathcal{O}_K)$. -/
def IsSphericalWhittaker {K : Type*} [Field K] [ValuativeRel K] {n : ℕ} {R : Type*} [CommRing R]
    (ψ : Multiplicative K →* Rˣ) (W : GL (Fin n) K → R) : Prop :=
  (∀ u : upperUnipotentSubgroup K n, ∀ g : GL (Fin n) K,
      W (u.1 * g) = (genericUnipotentChar ψ u : R) * W g) ∧
    (∀ g : GL (Fin n) K, ∀ k ∈ integralGL K n, W (g * k) = W g)

/-- Definitional unfolding of `IsSphericalWhittaker`. -/
theorem isSphericalWhittaker_def {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) (W : GL (Fin n) K → R) :
    IsSphericalWhittaker ψ W ↔
      (∀ u : upperUnipotentSubgroup K n, ∀ g : GL (Fin n) K,
          W (u.1 * g) = (genericUnipotentChar ψ u : R) * W g) ∧
        (∀ g : GL (Fin n) K, ∀ k ∈ integralGL K n, W (g * k) = W g) :=
  Iff.rfl

/-- Left $(N_n(K), \psi_N)$-equivariance of a spherical Whittaker function. -/
theorem IsSphericalWhittaker.map_unipotent_mul {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} {W : GL (Fin n) K → R}
    (hW : IsSphericalWhittaker ψ W) (u : upperUnipotentSubgroup K n) (g : GL (Fin n) K) :
    W (u.1 * g) = (genericUnipotentChar ψ u : R) * W g :=
  hW.1 u g

/-- Right $\mathrm{GL}_n(\mathcal{O}_K)$-invariance of a spherical Whittaker function. -/
theorem IsSphericalWhittaker.map_mul_integral {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} {W : GL (Fin n) K → R}
    (hW : IsSphericalWhittaker ψ W) (g : GL (Fin n) K) {k : GL (Fin n) K}
    (hk : k ∈ integralGL K n) :
    W (g * k) = W g :=
  hW.2 g k hk

/-- The identically zero function is always a spherical Whittaker function. -/
@[simp]
theorem isSphericalWhittaker_zero {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) :
    IsSphericalWhittaker ψ (0 : GL (Fin n) K → R) :=
  ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩

/-- Pointwise addition preserves `IsSphericalWhittaker`. -/
theorem IsSphericalWhittaker.add {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} {W₁ W₂ : GL (Fin n) K → R}
    (h₁ : IsSphericalWhittaker ψ W₁) (h₂ : IsSphericalWhittaker ψ W₂) :
    IsSphericalWhittaker ψ (W₁ + W₂) := by
  refine ⟨fun u g => ?_, fun g k hk => ?_⟩
  · simp [Pi.add_apply, h₁.map_unipotent_mul u g, h₂.map_unipotent_mul u g, mul_add]
  · simp [Pi.add_apply, h₁.map_mul_integral g hk, h₂.map_mul_integral g hk]

/-- Scalar multiplication by $c \in R$ preserves `IsSphericalWhittaker`. -/
theorem IsSphericalWhittaker.smul {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} (c : R) {W : GL (Fin n) K → R}
    (hW : IsSphericalWhittaker ψ W) :
    IsSphericalWhittaker ψ (c • W) := by
  refine ⟨fun u g => ?_, fun g k hk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, hW.map_unipotent_mul u g]
    ring
  · simp [Pi.smul_apply, hW.map_mul_integral g hk]

/-- The $R$-submodule of spherical Whittaker functions inside $\mathrm{GL}_n(K) \to R$. -/
def sphericalWhittakerSubmodule (K : Type*) [Field K] [ValuativeRel K] (n : ℕ)
    (R : Type*) [CommRing R] (ψ : Multiplicative K →* Rˣ) :
    Submodule R (GL (Fin n) K → R) where
  carrier := {W | IsSphericalWhittaker ψ W}
  zero_mem' := isSphericalWhittaker_zero ψ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hW := hW.smul c

/-- Membership in `sphericalWhittakerSubmodule` is `IsSphericalWhittaker`. -/
@[scoped simp]
theorem mem_sphericalWhittakerSubmodule_iff {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} {W : GL (Fin n) K → R} :
    W ∈ sphericalWhittakerSubmodule K n R ψ ↔ IsSphericalWhittaker ψ W :=
  Iff.rfl

/-- Conjugation of an elementary root unipotent by `diagTorus t`:
$a^{-1} u_{i,j}(x) a = u_{i,j}(t_j t_i^{-1} x)$. -/
theorem diagTorus_inv_mul_rootUnipotent_mul {K : Type*} [CommRing K] {n : ℕ}
    (t : Fin n → Kˣ) (i j : Fin n) (hij : i < j) (x : K) :
    (diagTorus t)⁻¹ * rootUnipotent i j hij x * diagTorus t =
      rootUnipotent i j hij (((t j * (t i)⁻¹ : Kˣ) : K) * x) := by
  have h := TauCeti.diagGL_mul_transvectionUnit_mul_inv (i := i) (j := j) hij.ne t⁻¹ x
  calc
    (diagTorus t)⁻¹ * rootUnipotent i j hij x * diagTorus t
        = TauCeti.diagGL t⁻¹ * TauCeti.transvectionUnit hij.ne x *
            (TauCeti.diagGL t⁻¹)⁻¹ := by
          rw [diagTorus, rootUnipotent, map_inv, inv_inv]
    _ = TauCeti.transvectionUnit hij.ne _ := h
    _ = rootUnipotent i j hij (((t j * (t i)⁻¹ : Kˣ) : K) * x) := by
          rw [rootUnipotent]
          congr 1
          simp only [Pi.inv_apply, inv_inv, Units.val_mul]
          ring

/-- Conjugation of $u_{i,j}(x)$ by a coweight torus element $a = \mathrm{diag}(\varpi^\mu)$:
$a^{-1} u_{i,j}(x) a = u_{i,j}(\varpi^{\mu_j - \mu_i} x)$. -/
theorem diagTorus_zpow_inv_mul_rootUnipotent_mul {K : Type*} [CommRing K] {n : ℕ}
    (ϖ : Kˣ) (μ : Fin n → ℤ) (i j : Fin n) (hij : i < j) (x : K) :
    (diagTorus (fun r => ϖ ^ (μ r)))⁻¹ * rootUnipotent i j hij x *
        diagTorus (fun r => ϖ ^ (μ r)) =
      rootUnipotent i j hij (((ϖ ^ (μ j - μ i) : Kˣ) : K) * x) := by
  rw [diagTorus_inv_mul_rootUnipotent_mul]
  have hpow : ϖ ^ μ j * (ϖ ^ μ i)⁻¹ = ϖ ^ (μ j - μ i) := by
    rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
  rw [hpow]

/-- Specialization of `diagTorus_zpow_inv_mul_rootUnipotent_mul` to adjacent simple-root
unipotents $u_{i, i+1}(x)$ on $\mathrm{GL}_{m+1}(K)$. -/
theorem diagTorus_zpow_inv_mul_adjacent_rootUnipotent_mul {K : Type*} [CommRing K] {m : ℕ}
    (ϖ : Kˣ) (μ : Fin (m + 1) → ℤ) (i : Fin m) (x : K) :
    (diagTorus (fun r => ϖ ^ (μ r)))⁻¹ *
        rootUnipotent i.castSucc i.succ i.castSucc_lt_succ x *
        diagTorus (fun r => ϖ ^ (μ r)) =
      rootUnipotent i.castSucc i.succ i.castSucc_lt_succ
        (((ϖ ^ (μ i.succ - μ i.castSucc) : Kˣ) : K) * x) :=
  diagTorus_zpow_inv_mul_rootUnipotent_mul ϖ μ i.castSucc i.succ i.castSucc_lt_succ x

/-- A coweight $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$ fails to be dominant (`¬ Antitone μ`) if and
only if it strictly increases across some simple root `(superdiagRow i, superdiagCol i)`. -/
theorem not_antitone_iff_exists_superdiag_lt {n : ℕ} {μ : Fin n → ℤ} :
    ¬ Antitone μ ↔ ∃ i : Fin (n - 1), μ (superdiagRow i) < μ (superdiagCol i) := by
  cases n with
  | zero =>
    constructor
    · intro h
      exact absurd (fun i => i.elim0) h
    · rintro ⟨i, _⟩
      exact i.elim0
  | succ m =>
    rw [Fin.antitone_iff_succ_le, not_forall]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, lt_of_not_ge hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, not_le_of_gt hi⟩

/-- Single-root vanishing step of Casselman–Shalika Lemma 5.1: if $\mu_i < \mu_{i+1}$ for some
simple root $i$, then every spherical Whittaker function for a conductor-zero character $\psi$
vanishes at $\mathrm{diag}(\varpi^\mu)$. -/
theorem sphericalWhittaker_eq_zero_of_superdiag_lt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin n) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin n → ℤ} (i : Fin (n - 1))
    (hμ : μ (superdiagRow i) < μ (superdiagCol i)) :
    W (diagTorus (fun r => ϖ ^ (μ r))) = 0 := by
  obtain ⟨u₀, hu₀⟩ := hψ.exists_unit_inv_uniformizer_ne_one hϖ
  set x : K := ((ϖ⁻¹ : Kˣ) : K) * (u₀ : K)
  set a : GL (Fin n) K := diagTorus (fun r => ϖ ^ (μ r))
  set r := superdiagRow i
  set s := superdiagCol i
  have hrs : r < s := superdiagRow_lt_superdiagCol i
  let nx : upperUnipotentSubgroup K n :=
    ⟨rootUnipotent r s hrs x, rootUnipotent_mem_upperUnipotentSubgroup r s hrs x⟩
  have hleft : W (nx.1 * a) = (ψ (Multiplicative.ofAdd x) : R) * W a := by
    rw [hW.map_unipotent_mul nx a, genericUnipotentChar_rootUnipotent_adjacent ψ i x]
  set d : ℤ := μ s - μ r
  have hd : 1 ≤ d := by omega
  have hpow_int : ((ϖ ^ (d - 1) : Kˣ) : K) ∈ 𝒪[K] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd]
    omega
  have hy_eq : ((ϖ ^ d : Kˣ) : K) * x = ((ϖ ^ (d - 1) : Kˣ) : K) * (u₀ : K) := by
    have hunit : (ϖ ^ d : Kˣ) * ϖ⁻¹ = ϖ ^ (d - 1) := by
      rw [← zpow_neg_one, ← zpow_add, ← sub_eq_add_neg]
    calc
      ((ϖ ^ d : Kˣ) : K) * (((ϖ⁻¹ : Kˣ) : K) * (u₀ : K))
          = (((ϖ ^ d * ϖ⁻¹ : Kˣ) : K)) * (u₀ : K) := by rw [Units.val_mul, mul_assoc]
      _ = ((ϖ ^ (d - 1) : Kˣ) : K) * (u₀ : K) := by rw [hunit]
  have hy_int : ((ϖ ^ d : Kˣ) : K) * x ∈ 𝒪[K] := by
    rw [hy_eq]
    exact 𝒪[K].mul_mem hpow_int u₀.2
  have hconj_mem : a⁻¹ * nx.1 * a ∈ integralGL K n := by
    change (diagTorus (fun q => ϖ ^ (μ q)))⁻¹ * rootUnipotent r s hrs x *
      diagTorus (fun q => ϖ ^ (μ q)) ∈ integralGL K n
    rw [diagTorus_zpow_inv_mul_rootUnipotent_mul, rootUnipotent_mem_integralGL_iff]
    exact hy_int
  have hright : W (nx.1 * a) = W a := by
    have hfactor : nx.1 * a = a * (a⁻¹ * nx.1 * a) := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hfactor, hW.map_mul_integral a hconj_mem]
  have hdiff : ((ψ (Multiplicative.ofAdd x) : R) - 1) * W a = 0 := by
    rw [sub_mul, one_mul, ← hleft, hright, sub_self]
  have hne_zero : (ψ (Multiplicative.ofAdd x) : R) - 1 ≠ 0 := by
    intro hsub
    apply hu₀
    apply Units.ext
    exact sub_eq_zero.mp hsub
  exact (mul_eq_zero.mp hdiff).resolve_left hne_zero

/-- **Casselman–Shalika Non-Dominant Vanishing (Lemma 5.1)**: over an integral domain $R$, if
$\psi$ has conductor zero and $\varpi$ is a uniformizer of $K$, every spherical Whittaker function
$W$ vanishes at $\mathrm{diag}(\varpi^\mu)$ whenever $\mu$ is not dominant (`¬ Antitone μ`). -/
theorem sphericalWhittaker_eq_zero_of_not_antitone {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin n) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin n → ℤ} (hμ : ¬ Antitone μ) :
    W (diagTorus (fun r => ϖ ^ (μ r))) = 0 := by
  obtain ⟨i, hi⟩ := not_antitone_iff_exists_superdiag_lt.mp hμ
  exact sphericalWhittaker_eq_zero_of_superdiag_lt hψ hϖ hW i hi

/-- Contrapositive of Casselman–Shalika Lemma 5.1: if $W(\mathrm{diag}(\varpi^\mu)) \ne 0$, then
$\mu$ is dominant (`Antitone μ`). -/
theorem antitone_of_sphericalWhittaker_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin n) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin n → ℤ}
    (hne : W (diagTorus (fun r => ϖ ^ (μ r))) ≠ 0) :
    Antitone μ := by
  by_contra hnot
  exact hne (sphericalWhittaker_eq_zero_of_not_antitone hψ hϖ hW hnot)

/-! ### 5. Mirabolic Embedding, Schwartz Cutoff, and Effective Dominant Support -/

/-- Mirabolic upper-left block embedding $\mathrm{GL}_n(K) \hookrightarrow \mathrm{GL}_{n+1}(K)$,
$g \mapsto \mathrm{diag}(g, 1)$. -/
def mirabolicEmbed (K : Type*) [Semiring K] (n : ℕ) : GL (Fin n) K →* GL (Fin (n + 1)) K :=
  TauCeti.glBlockSucc K n

/-- Underlying matrix of `mirabolicEmbed K n g`. -/
@[scoped simp]
theorem coe_mirabolicEmbed {K : Type*} [Semiring K] {n : ℕ} (g : GL (Fin n) K) :
    (mirabolicEmbed K n g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      Matrix.blockSucc (g : Matrix (Fin n) (Fin n) K) :=
  TauCeti.coe_glBlockSucc K n g

/-- Injectivity of `mirabolicEmbed K n`. -/
theorem mirabolicEmbed_injective (K : Type*) [Semiring K] (n : ℕ) :
    Function.Injective (mirabolicEmbed K n) :=
  TauCeti.glBlockSucc_injective K n

/-- Compatibility of `mirabolicEmbed` with `diagTorus`: appending $1$ in the last slot. -/
@[simp]
theorem mirabolicEmbed_diagTorus {K : Type*} [Semiring K] {n : ℕ} (t : Fin n → Kˣ) :
    mirabolicEmbed K n (diagTorus t) = diagTorus (Fin.snoc t 1) :=
  TauCeti.glBlockSucc_diagGL K n t

/-- On coweight torus elements, `mirabolicEmbed` appends $0$ to the coweight tuple. -/
theorem mirabolicEmbed_diagTorus_zpow {K : Type*} [DivisionRing K] {n : ℕ} (ϖ : Kˣ)
    (μ : Fin n → ℤ) :
    mirabolicEmbed K n (diagTorus (fun i => ϖ ^ (μ i))) =
      diagTorus (fun i => ϖ ^ (Fin.snoc (α := fun _ => ℤ) μ 0 i)) := by
  rw [mirabolicEmbed_diagTorus]
  congr 1
  ext i
  induction i using Fin.lastCases with
  | last => simp
  | cast j => simp

/-- `mirabolicEmbed` maps $N_n(K)$ into $N_{n+1}(K)$. -/
theorem mirabolicEmbed_mem_upperUnipotentSubgroup {K : Type*} [Ring K] {n : ℕ}
    {u : GL (Fin n) K} (hu : u ∈ upperUnipotentSubgroup K n) :
    mirabolicEmbed K n u ∈ upperUnipotentSubgroup K (n + 1) := by
  rw [mem_upperUnipotentSubgroup_iff] at hu ⊢
  rw [coe_mirabolicEmbed, Matrix.isUpperUnitriangular_def]
  refine ⟨?_, ?_⟩
  · intro a b hba
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd hba (lt_irrefl _)
      | cast j => simp
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact absurd hba (not_lt_of_ge (Fin.le_last i.castSucc))
      | cast j =>
        simp only [Matrix.blockSucc_castSucc_castSucc]
        exact hu.isUpperTriangular (Fin.castSucc_lt_castSucc_iff.mp hba)
  · intro a
    induction a using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Matrix.blockSucc_castSucc_castSucc]
      exact hu.apply_diag i

/-- `mirabolicEmbed` preserves the generic unipotent character because the extra superdiagonal
entry $(n - 1, n)$ of $\mathrm{diag}(u, 1)$ vanishes and $\psi(0) = 1$. -/
@[scoped simp]
theorem genericUnipotentChar_mirabolicEmbed {K : Type*} [CommRing K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) (u : upperUnipotentSubgroup K n) :
    genericUnipotentChar ψ
      ⟨mirabolicEmbed K n u.1, mirabolicEmbed_mem_upperUnipotentSubgroup u.2⟩ =
      genericUnipotentChar ψ u := by
  cases n with
  | zero =>
    simp [genericUnipotentChar_apply]
  | succ m =>
    let M : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
      Matrix.blockSucc ((u.1 : GL (Fin (m + 1)) K) : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    calc
      genericUnipotentChar ψ
          ⟨mirabolicEmbed K (m + 1) u.1, mirabolicEmbed_mem_upperUnipotentSubgroup u.2⟩
          = ∏ i : Fin (m + 1), ψ (Multiplicative.ofAdd (M (superdiagRow i) (superdiagCol i))) := by
            rw [genericUnipotentChar_apply]
            apply Finset.prod_congr rfl
            intro i _
            have hentry :
                ((mirabolicEmbed K (m + 1) u.1 : GL (Fin (m + 2)) K) :
                  Matrix (Fin (m + 2)) (Fin (m + 2)) K) (superdiagRow i) (superdiagCol i) =
                M (superdiagRow i) (superdiagCol i) := by
              rw [coe_mirabolicEmbed]
            exact congrArg (fun z => ψ (Multiplicative.ofAdd z)) hentry
      _ = genericUnipotentChar ψ u := by
            rw [Fin.prod_univ_castSucc, genericUnipotentChar_apply]
            have hlast : M (superdiagRow (Fin.last m)) (superdiagCol (Fin.last m)) = 0 := by
              have hr : (superdiagRow (Fin.last m) : Fin (m + 2)) = (Fin.last m).castSucc := rfl
              have hc : (superdiagCol (Fin.last m) : Fin (m + 2)) = Fin.last (m + 1) := rfl
              rw [hr, hc]
              exact Matrix.blockSucc_castSucc_last _ _
            rw [hlast, ofAdd_zero, map_one, mul_one]
            apply Finset.prod_congr rfl
            intro i _
            have hr : superdiagRow (n := m + 2) i.castSucc =
                (superdiagRow (n := m + 1) i).castSucc := rfl
            have hc : superdiagCol (n := m + 2) i.castSucc =
                (superdiagCol (n := m + 1) i).castSucc := rfl
            rw [hr, hc]
            simp [M]

/-- `mirabolicEmbed` maps $\mathrm{GL}_n(\mathcal{O}_K)$ into $\mathrm{GL}_{n+1}(\mathcal{O}_K)$. -/
theorem mirabolicEmbed_mem_integralGL {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {k : GL (Fin n) K} (hk : k ∈ integralGL K n) :
    mirabolicEmbed K n k ∈ integralGL K (n + 1) := by
  rcases hk with ⟨k₀, rfl⟩
  refine ⟨mirabolicEmbed 𝒪[K] n k₀, ?_⟩
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_map_apply, coe_mirabolicEmbed, coe_mirabolicEmbed,
    Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_blockSucc]

/-- Restricting a spherical Whittaker function along `mirabolicEmbed` yields a spherical Whittaker
function on $\mathrm{GL}_n(K)$. -/
theorem IsSphericalWhittaker.comp_mirabolicEmbed {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} {W : GL (Fin (n + 1)) K → R}
    (hW : IsSphericalWhittaker ψ W) :
    IsSphericalWhittaker ψ (W ∘ mirabolicEmbed K n) := by
  refine ⟨fun u g => ?_, fun g k hk => ?_⟩
  · simp only [Function.comp_apply, map_mul]
    let u' : upperUnipotentSubgroup K (n + 1) :=
      ⟨mirabolicEmbed K n u.1, mirabolicEmbed_mem_upperUnipotentSubgroup u.2⟩
    calc
      W (mirabolicEmbed K n u.1 * mirabolicEmbed K n g)
          = W (u'.1 * mirabolicEmbed K n g) := rfl
      _ = (genericUnipotentChar ψ u' : R) * W (mirabolicEmbed K n g) :=
          hW.map_unipotent_mul u' (mirabolicEmbed K n g)
      _ = (genericUnipotentChar ψ u : R) * W (mirabolicEmbed K n g) := by
          rw [genericUnipotentChar_mirabolicEmbed]
  · simp only [Function.comp_apply, map_mul]
    exact hW.map_mul_integral (mirabolicEmbed K n g) (mirabolicEmbed_mem_integralGL hk)

/-- Standard lattice Schwartz indicator $\mathbf{1}_{\mathcal{O}_K^m} : K^m \to R$ used in the
Godement–Jacquet and Jacquet–Piatetski-Shapiro–Shalika equal-rank Zeta integrals. -/
def bottomIndicator {K : Type*} [Field K] [ValuativeRel K] (R : Type*) [Zero R] [One R]
    {m : ℕ} (v : Fin m → K) : R :=
  Set.indicator {w : Fin m → K | ∀ i : Fin m, w i ∈ 𝒪[K]} (fun _ => (1 : R)) v

/-- `bottomIndicator` evaluates to $1$ on integral vectors $v \in \mathcal{O}_K^m$. -/
@[simp]
theorem bottomIndicator_of_forall_mem {K : Type*} [Field K] [ValuativeRel K]
    (R : Type*) [Zero R] [One R] {m : ℕ} {v : Fin m → K} (hv : ∀ i : Fin m, v i ∈ 𝒪[K]) :
    bottomIndicator R v = 1 :=
  Set.indicator_of_mem hv _

/-- `bottomIndicator` evaluates to $0$ whenever some coordinate lies outside $\mathcal{O}_K$. -/
theorem bottomIndicator_of_exists_notMem {K : Type*} [Field K] [ValuativeRel K]
    (R : Type*) [Zero R] [One R] {m : ℕ} {v : Fin m → K} (hv : ¬ ∀ i : Fin m, v i ∈ 𝒪[K]) :
    bottomIndicator R v = 0 :=
  Set.indicator_of_notMem hv _

/-- Right $\mathrm{GL}_m(\mathcal{O}_K)$-invariance of the lattice Schwartz indicator
`bottomIndicator` under row-vector multiplication $v \mapsto v k$. -/
theorem bottomIndicator_vecMul_integralGL {K : Type*} [Field K] [ValuativeRel K]
    (R : Type*) [Zero R] [One R] {m : ℕ} (v : Fin m → K) {k : GL (Fin m) K}
    (hk : k ∈ integralGL K m) :
    bottomIndicator R (Matrix.vecMul v (k : Matrix (Fin m) (Fin m) K)) = bottomIndicator R v := by
  have hk_ent := mem_integralGL_iff_entries.mp hk
  have hiff : (∀ i : Fin m, Matrix.vecMul v (k : Matrix (Fin m) (Fin m) K) i ∈ 𝒪[K]) ↔
      (∀ i : Fin m, v i ∈ 𝒪[K]) := by
    constructor
    · intro hvk i
      have hv_eq : Matrix.vecMul (Matrix.vecMul v (k : Matrix (Fin m) (Fin m) K))
          ((k⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = v := by
        rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      rw [← hv_eq]
      simp only [Matrix.vecMul, dotProduct]
      exact 𝒪[K].sum_mem fun j _ => 𝒪[K].mul_mem (hvk j) (hk_ent.2 j i)
    · intro hv i
      simp only [Matrix.vecMul, dotProduct]
      exact 𝒪[K].sum_mem fun j _ => 𝒪[K].mul_mem (hv j) (hk_ent.1 j i)
  by_cases hv : ∀ i : Fin m, v i ∈ 𝒪[K]
  · rw [bottomIndicator_of_forall_mem R hv, bottomIndicator_of_forall_mem R (hiff.mpr hv)]
  · rw [bottomIndicator_of_exists_notMem R hv,
      bottomIndicator_of_exists_notMem R (fun h => hv (hiff.mp h))]

/-- Last standard basis row vector $e_n = (0, \dots, 0, 1) \in K^{n+1}$. -/
def bottomRowVec {K : Type*} [Semiring K] (n : ℕ) : Fin (n + 1) → K :=
  Pi.single (Fin.last n) 1

/-- Appending $0$ to a coweight $\mu : \mathrm{Fin}\,n \to \mathbb{Z}$ produces a dominant coweight
on $\mathrm{Fin}(n + 1)$ if and only if $\mu$ is dominant and entrywise nonnegative. -/
theorem antitone_snoc_zero_iff {n : ℕ} {μ : Fin n → ℤ} :
    Antitone (Fin.snoc μ (0 : ℤ)) ↔ Antitone μ ∧ ∀ i : Fin n, 0 ≤ μ i := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simpa using h (Fin.castSucc_le_castSucc_iff.mpr hij)
    · simpa using h (Fin.le_last i.castSucc)
  · rintro ⟨hanti, hnonneg⟩ a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => simp
      | cast j => exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last j))
    | cast i =>
      induction b using Fin.lastCases with
      | last => simpa using hnonneg i
      | cast j => simpa using hanti (Fin.castSucc_le_castSucc_iff.mp hab)

/-- For a dominant weight $\mu \in \mathrm{DominantWeight}\,n$, `Fin.snoc μ.1 0` is dominant if and
only if $\mu$ is polynomial (`TauCeti.DominantWeight.IsPolynomial`). -/
theorem antitone_snoc_zero_iff_isPolynomial {n : ℕ} (μ : TauCeti.DominantWeight n) :
    Antitone (Fin.snoc μ.1 (0 : ℤ)) ↔ TauCeti.DominantWeight.IsPolynomial μ := by
  rw [antitone_snoc_zero_iff, TauCeti.DominantWeight.isPolynomial_def]
  exact ⟨fun h => h.2, fun h => ⟨μ.2, h⟩⟩

/-- Evaluation of `bottomIndicator` on $e_n \cdot \mathrm{diag}(\varpi^\mu)$: equal to $1$ when
$\mu_n \ge 0$ and $0$ when $\mu_n < 0$. -/
theorem bottomIndicator_bottomRowVec_diagTorus_zpow {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (R : Type*) [Zero R] [One R] {n : ℕ}
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) (μ : Fin (n + 1) → ℤ) :
    bottomIndicator R
      (Matrix.vecMul (bottomRowVec n)
        (diagTorus (fun r => ϖ ^ (μ r)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) =
      if 0 ≤ μ (Fin.last n) then 1 else 0 := by
  have hvec : Matrix.vecMul (bottomRowVec (K := K) n)
      (diagTorus (fun r => ϖ ^ (μ r)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      Pi.single (Fin.last n) ((ϖ ^ (μ (Fin.last n)) : Kˣ) : K) := by
    ext j
    rw [bottomRowVec, Matrix.single_vecMul, one_smul, Matrix.row_apply, diagTorus_apply]
    split_ifs with hj
    · subst hj
      simp
    · rw [Pi.single_eq_of_ne (Ne.symm hj)]
  rw [hvec]
  have hlast_iff : ((ϖ ^ (μ (Fin.last n)) : Kˣ) : K) ∈ 𝒪[K] ↔ 0 ≤ μ (Fin.last n) := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd]
  split_ifs with h0
  · apply bottomIndicator_of_forall_mem
    intro j
    by_cases hj : j = Fin.last n
    · subst hj
      rw [Pi.single_eq_same]
      exact hlast_iff.mpr h0
    · rw [Pi.single_eq_of_ne hj]
      exact 𝒪[K].zero_mem
  · apply bottomIndicator_of_exists_notMem
    intro hall
    have hmem := hall (Fin.last n)
    rw [Pi.single_eq_same] at hmem
    exact h0 (hlast_iff.mp hmem)

/-- **Mirabolic Effective Dominant Support**: for a conductor-zero character $\psi$, uniformizer
$\varpi$, and spherical Whittaker function $W$ on $\mathrm{GL}_{n+1}(K)$, the mirabolic restriction
$(W \circ \mathrm{mirabolicEmbed})(\mathrm{diag}(\varpi^\mu))$ vanishes unless $\mu$ is dominant
and entrywise nonnegative (`Antitone μ ∧ ∀ i, 0 ≤ μ i`). -/
theorem mirabolic_sphericalWhittaker_eq_zero_of_not_effective {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin (n + 1)) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin n → ℤ}
    (hμ : ¬ (Antitone μ ∧ ∀ i : Fin n, 0 ≤ μ i)) :
    W (mirabolicEmbed K n (diagTorus (fun i => ϖ ^ (μ i)))) = 0 := by
  rw [mirabolicEmbed_diagTorus_zpow]
  have hnot_snoc : ¬ Antitone (Fin.snoc (α := fun _ => ℤ) μ 0) := by
    rw [antitone_snoc_zero_iff]
    exact hμ
  exact sphericalWhittaker_eq_zero_of_not_antitone hψ hϖ hW hnot_snoc

/-- Contrapositive of `mirabolic_sphericalWhittaker_eq_zero_of_not_effective`: nonvanishing of the
mirabolic restriction forces $\mu$ to be an effective/polynomial dominant coweight. -/
theorem effective_dominant_of_mirabolic_sphericalWhittaker_ne_zero {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin (n + 1)) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin n → ℤ}
    (hne : W (mirabolicEmbed K n (diagTorus (fun i => ϖ ^ (μ i)))) ≠ 0) :
    Antitone μ ∧ ∀ i : Fin n, 0 ≤ μ i := by
  by_contra hnot
  exact hne (mirabolic_sphericalWhittaker_eq_zero_of_not_effective hψ hϖ hW hnot)

/-- **JPSS Schwartz-Cutoff Support Theorem**: for a conductor-zero character $\psi$, uniformizer
$\varpi$, and spherical Whittaker function $W$ on $\mathrm{GL}_{n+1}(K)$, the product
$W(\mathrm{diag}(\varpi^\mu))\,\mathbf{1}_{\mathcal{O}_K^{n+1}}(e_n\,\mathrm{diag}(\varpi^\mu))$
vanishes unless $\mu$ is dominant and entrywise nonnegative (`Antitone μ ∧ ∀ i, 0 ≤ μ i`). -/
theorem jpss_schwartz_support_eq_zero_of_not_effective {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin (n + 1)) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin (n + 1) → ℤ}
    (hμ : ¬ (Antitone μ ∧ ∀ i : Fin (n + 1), 0 ≤ μ i)) :
    W (diagTorus (fun r => ϖ ^ (μ r))) *
      bottomIndicator R
        (Matrix.vecMul (bottomRowVec n)
          (diagTorus (fun r => ϖ ^ (μ r)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) = 0 := by
  by_cases hanti : Antitone μ
  · have hnot_nonneg : ¬ ∀ i : Fin (n + 1), 0 ≤ μ i := fun hall => hμ ⟨hanti, hall⟩
    have hnot_last : ¬ (0 ≤ μ (Fin.last n)) := by
      intro hlast
      exact hnot_nonneg fun i => hlast.trans (hanti (Fin.le_last i))
    rw [bottomIndicator_bottomRowVec_diagTorus_zpow R hϖ μ]
    split_ifs
    exact mul_zero _
  · rw [sphericalWhittaker_eq_zero_of_not_antitone hψ hϖ hW hanti, zero_mul]

/-- Nonvanishing of the JPSS Schwartz-cutoff integrand at $\mathrm{diag}(\varpi^\mu)$ forces $\mu$
to belong to `TauCeti.DominantWeight (n + 1)` and satisfy `TauCeti.DominantWeight.IsPolynomial`. -/
theorem isPolynomial_of_jpss_schwartz_support_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ)
    {ϖ : Kˣ} (hϖ : TauCeti.IsUniformizer K ϖ) {W : GL (Fin (n + 1)) K → R}
    (hW : IsSphericalWhittaker ψ W) {μ : Fin (n + 1) → ℤ}
    (hne : W (diagTorus (fun r => ϖ ^ (μ r))) *
      bottomIndicator R
        (Matrix.vecMul (bottomRowVec n)
          (diagTorus (fun r => ϖ ^ (μ r)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) ≠ 0) :
    ∃ hanti : Antitone μ, TauCeti.DominantWeight.IsPolynomial ⟨μ, hanti⟩ := by
  have heff : Antitone μ ∧ ∀ i : Fin (n + 1), 0 ≤ μ i := by
    by_contra hnot
    exact hne (jpss_schwartz_support_eq_zero_of_not_effective hψ hϖ hW hnot)
  exact ⟨heff.1, (TauCeti.DominantWeight.isPolynomial_def ⟨μ, heff.1⟩).mpr heff.2⟩

/-! ### 6. Identity-Cell Spherical Whittaker Vector, Sharpness, and Concrete Witnesses -/

/-- Canonical spherical Whittaker test vector supported on the identity Iwasawa double coset
$N_n(K)\,\mathrm{GL}_n(\mathcal{O}_K) \subseteq \mathrm{GL}_n(K)$: equal to $\psi_N(u)$ whenever
$g = u k$ with $u \in N_n(K)$ and $k \in \mathrm{GL}_n(\mathcal{O}_K)$, and $0$ outside
$N_n(K)\,\mathrm{GL}_n(\mathcal{O}_K)$. -/
def unitCellWhittaker {K : Type*} [Field K] [ValuativeRel K] {n : ℕ} {R : Type*} [CommRing R]
    (ψ : Multiplicative K →* Rˣ) (g : GL (Fin n) K) : R := by
  classical
  exact if h : ∃ u : upperUnipotentSubgroup K n, ∃ k ∈ integralGL K n, u.1 * k = g
    then (genericUnipotentChar ψ (Classical.choose h) : R)
    else 0

/-- Whenever $\psi$ is trivial on $\mathcal{O}_K$, `unitCellWhittaker ψ` is well-defined on every
product $u k \in N_n(K)\,\mathrm{GL}_n(\mathcal{O}_K)$ and evaluates to $\psi_N(u)$. -/
theorem unitCellWhittaker_mul_of_mem {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ}
    (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1)
    (u : upperUnipotentSubgroup K n) {k : GL (Fin n) K} (hk : k ∈ integralGL K n) :
    unitCellWhittaker ψ (u.1 * k) = (genericUnipotentChar ψ u : R) := by
  classical
  have hex : ∃ u' : upperUnipotentSubgroup K n, ∃ k' ∈ integralGL K n, u'.1 * k' = u.1 * k :=
    ⟨u, k, hk, rfl⟩
  rw [unitCellWhittaker]
  split_ifs
  set u' := Classical.choose hex
  obtain ⟨k', hk', heq⟩ := Classical.choose_spec hex
  have heq' : u'.1 * k' = u.1 * k := heq
  have hquot_mem : (u⁻¹ * u').1 ∈ integralGL K n := by
    have hmat : (u⁻¹ * u').1 = k * k'⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      apply mul_right_cancel (b := k')
      rw [inv_mul_cancel_right, mul_assoc, heq', inv_mul_cancel_left]
    rw [hmat]
    exact (integralGL K n).mul_mem hk ((integralGL K n).inv_mem hk')
  have hchar_one : genericUnipotentChar ψ (u⁻¹ * u') = 1 :=
    genericUnipotentChar_eq_one_of_mem_integralGL hψ hquot_mem
  rw [map_mul, map_inv, inv_mul_eq_one] at hchar_one
  rw [← hchar_one]

/-- `unitCellWhittaker ψ` evaluates to $1$ at the identity matrix when $\psi$ is trivial on
$\mathcal{O}_K$. -/
theorem unitCellWhittaker_one {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ}
    (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1) :
    unitCellWhittaker ψ (1 : GL (Fin n) K) = 1 := by
  have h := unitCellWhittaker_mul_of_mem (R := R) hψ (1 : upperUnipotentSubgroup K n)
    (integralGL K n).one_mem
  simpa using h

/-- Exact vanishing of `unitCellWhittaker ψ` outside $N_n(K)\,\mathrm{GL}_n(\mathcal{O}_K)$. -/
theorem unitCellWhittaker_eq_zero_of_not_exists {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) {g : GL (Fin n) K}
    (hg : ¬ ∃ u : upperUnipotentSubgroup K n, ∃ k ∈ integralGL K n, u.1 * k = g) :
    unitCellWhittaker (R := R) ψ g = 0 := by
  classical
  rw [unitCellWhittaker]
  split_ifs
  rfl

/-- Whenever $\psi$ vanishes on $\mathcal{O}_K$, `unitCellWhittaker ψ` satisfies
`IsSphericalWhittaker ψ`. -/
theorem isSphericalWhittaker_unitCellWhittaker {K : Type*} [Field K] [ValuativeRel K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ}
    (hψ : ∀ x ∈ 𝒪[K], ψ (Multiplicative.ofAdd x) = 1) :
    IsSphericalWhittaker ψ (unitCellWhittaker (n := n) (R := R) ψ) := by
  classical
  refine ⟨fun u g => ?_, fun g k hk => ?_⟩
  · by_cases hg : ∃ u₀ : upperUnipotentSubgroup K n, ∃ k₀ ∈ integralGL K n, u₀.1 * k₀ = g
    · obtain ⟨u₀, k₀, hk₀, rfl⟩ := hg
      have hmul : (u * u₀).1 * k₀ = u.1 * (u₀.1 * k₀) := by
        rw [Subgroup.coe_mul, mul_assoc]
      rw [← hmul, unitCellWhittaker_mul_of_mem hψ (u * u₀) hk₀,
        unitCellWhittaker_mul_of_mem hψ u₀ hk₀, map_mul, Units.val_mul]
    · have hug : ¬ ∃ u₁ : upperUnipotentSubgroup K n,
          ∃ k₁ ∈ integralGL K n, u₁.1 * k₁ = u.1 * g := by
        rintro ⟨u₁, k₁, hk₁, h1⟩
        apply hg
        refine ⟨u⁻¹ * u₁, k₁, hk₁, ?_⟩
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, h1, inv_mul_cancel_left]
      rw [unitCellWhittaker_eq_zero_of_not_exists ψ hug,
        unitCellWhittaker_eq_zero_of_not_exists ψ hg, mul_zero]
  · by_cases hg : ∃ u₀ : upperUnipotentSubgroup K n, ∃ k₀ ∈ integralGL K n, u₀.1 * k₀ = g
    · obtain ⟨u₀, k₀, hk₀, rfl⟩ := hg
      rw [mul_assoc,
        unitCellWhittaker_mul_of_mem hψ u₀ ((integralGL K n).mul_mem hk₀ hk),
        unitCellWhittaker_mul_of_mem hψ u₀ hk₀]
    · have hgk : ¬ ∃ u₁ : upperUnipotentSubgroup K n,
          ∃ k₁ ∈ integralGL K n, u₁.1 * k₁ = g * k := by
        rintro ⟨u₁, k₁, hk₁, h1⟩
        apply hg
        refine ⟨u₁, k₁ * k⁻¹, (integralGL K n).mul_mem hk₁ ((integralGL K n).inv_mem hk), ?_⟩
        rw [← mul_assoc, h1, mul_inv_cancel_right]
      rw [unitCellWhittaker_eq_zero_of_not_exists ψ hgk,
        unitCellWhittaker_eq_zero_of_not_exists ψ hg]

/-- Every conductor-zero character $\psi$ admits the canonical nonzero spherical Whittaker function
`unitCellWhittaker ψ`. -/
theorem HasConductorZero.isSphericalWhittaker_unitCellWhittaker {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ) :
    IsSphericalWhittaker ψ (unitCellWhittaker (n := n) (R := R) ψ) :=
  Automorphic.WhittakerSupport.isSphericalWhittaker_unitCellWhittaker hψ.1

/-- Exact torus support of `unitCellWhittaker ψ`: for a uniformizer $\varpi$,
`unitCellWhittaker ψ (diagTorus (fun r => ϖ ^ (μ r)))` vanishes at every nonzero coweight
$\mu \ne 0$. -/
theorem unitCellWhittaker_diagTorus_zpow_eq_zero_of_ne_zero {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    {R : Type*} [CommRing R] (ψ : Multiplicative K →* Rˣ) {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) {μ : Fin n → ℤ} (hμ : μ ≠ 0) :
    unitCellWhittaker (R := R) ψ (diagTorus (fun r => ϖ ^ (μ r))) = 0 := by
  apply unitCellWhittaker_eq_zero_of_not_exists
  rintro ⟨u, k, hk, heq⟩
  apply hμ
  ext r
  change μ r = 0
  have hk_ent := mem_integralGL_iff_entries.mp hk
  have hk_eq : k = (u⁻¹ : upperUnipotentSubgroup K n).1 * diagTorus (fun q => ϖ ^ (μ q)) := by
    rw [Subgroup.coe_inv]
    exact eq_inv_mul_of_mul_eq heq
  have hkinv_eq : k⁻¹ = (diagTorus (fun q => ϖ ^ (μ q)))⁻¹ * u.1 := by
    rw [hk_eq, mul_inv_rev, Subgroup.coe_inv, inv_inv]
  have hpos_mem : ((ϖ ^ (μ r) : Kˣ) : K) ∈ 𝒪[K] := by
    have hent := hk_ent.1 r r
    rw [hk_eq, Units.val_mul, coe_diagTorus, Matrix.mul_diagonal] at hent
    have hd1 : (((u⁻¹ : upperUnipotentSubgroup K n).1 : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) r r = 1 :=
      TauCeti.UpperUnitriangularGroup.apply_diag u⁻¹ r
    rwa [hd1, one_mul] at hent
  have hneg_mem : ((ϖ ^ (-μ r) : Kˣ) : K) ∈ 𝒪[K] := by
    have hent := hk_ent.2 r r
    rw [hkinv_eq, ← map_inv diagTorus, Units.val_mul, coe_diagTorus, Matrix.diagonal_mul] at hent
    have hd2 : ((u.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r r = 1 :=
      TauCeti.UpperUnitriangularGroup.apply_diag u r
    rwa [hd2, mul_one, Pi.inv_apply, ← zpow_neg] at hent
  have hge : 0 ≤ μ r := by
    rwa [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd] at hpos_mem
  have hle : 0 ≤ -μ r := by
    rwa [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one ((TauCeti.isUniformizer_def ϖ).mp hϖ),
      toAdd_ofAdd] at hneg_mem
  omega

/-- Constant function $W = 1$ is a spherical Whittaker function for the trivial additive
character $\psi = 1$. -/
theorem isSphericalWhittaker_const_one (K : Type*) [Field K] [ValuativeRel K] (n : ℕ)
    (R : Type*) [CommRing R] :
    IsSphericalWhittaker (1 : Multiplicative K →* Rˣ) (fun _ : GL (Fin n) K => (1 : R)) := by
  refine ⟨fun u _ => ?_, fun _ _ _ => rfl⟩
  simp

/-- **Sharpness of `HasConductorZero` (trivial character)**: for the trivial character $\psi = 1$
(which is trivial on $\varpi^{-1}\mathcal{O}_K$), the constant function $W = 1$ satisfies
`IsSphericalWhittaker 1 W`, yet $W(\mathrm{diag}(\varpi^{(0, 1)})) = 1 \ne 0$ at the non-dominant
coweight $\lambda = (0, 1)$. -/
theorem trivialChar_sharpness_counterexample (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (R : Type*) [CommRing R] [Nontrivial R]
    (ϖ : Kˣ) :
    ¬ HasConductorZero K (1 : Multiplicative K →* Rˣ) ∧
      ¬ Antitone (![(0 : ℤ), 1] : Fin 2 → ℤ) ∧
      IsSphericalWhittaker (1 : Multiplicative K →* Rˣ) (fun _ : GL (Fin 2) K => (1 : R)) ∧
      (fun _ : GL (Fin 2) K => (1 : R))
        (diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r))) ≠ 0 := by
  refine ⟨fun h0 => h0.ne_one rfl, ?_, isSphericalWhittaker_const_one K 2 R, one_ne_zero⟩
  intro hanti
  have hle : (1 : ℤ) ≤ 0 := hanti (by decide : (0 : Fin 2) ≤ 1)
  omega

/-- **Strong Sharpness of `HasConductorZero` (nontrivial character of deeper conductor)**:
for any conductor-zero character $\psi$ and uniformizer $\varpi$, the shifted character
$\psi_1(x) = \psi(\varpi x)$ is nontrivial ($\psi_1 \ne 1$) and vanishes on $\mathcal{O}_K$, yet
fails `HasConductorZero` and admits a spherical Whittaker function $W_1$ on $\mathrm{GL}_2(K)$
with $W_1(\mathrm{diag}(1, \varpi)) = 1 \ne 0$ at the non-dominant coweight $(0, 1)$. -/
theorem deeperConductor_nontrivial_sharpness_counterexample {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {R : Type*} [CommRing R] [Nontrivial R]
    {ψ : Multiplicative K →* Rˣ} (hψ : HasConductorZero K ψ) {ϖ : Kˣ}
    (hϖ : TauCeti.IsUniformizer K ϖ) :
    let ψ₁ := unitScaleAddChar ϖ ψ
    ψ₁ ≠ 1 ∧
      (∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1) ∧
      ¬ HasConductorZero K ψ₁ ∧
      ∃ W₁ : GL (Fin 2) K → R,
        IsSphericalWhittaker ψ₁ W₁ ∧
          W₁ (diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r))) = 1 ∧
          W₁ (diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r))) ≠ 0 := by
  intro ψ₁
  have hϖ_int : (ϖ : K) ∈ 𝒪[K] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]
    omega
  have hψ₁_ne : ψ₁ ≠ 1 := by
    obtain ⟨u₀, hu₀⟩ := hψ.exists_unit_inv_uniformizer_ne_one hϖ
    intro h1
    apply hu₀
    have heval := congrArg (fun φ : Multiplicative K →* Rˣ =>
      φ (Multiplicative.ofAdd (((ϖ ^ (-2 : ℤ) : Kˣ) : K) * (u₀ : K)))) h1
    simp only [MonoidHom.one_apply, ψ₁, unitScaleAddChar_ofAdd] at heval
    have hmul : (ϖ : K) * (((ϖ ^ (-2 : ℤ) : Kˣ) : K) * (u₀ : K)) =
        ((ϖ⁻¹ : Kˣ) : K) * (u₀ : K) := by
      have hunit : ϖ * ϖ ^ (-2 : ℤ) = ϖ⁻¹ := by
        calc
          ϖ * ϖ ^ (-2 : ℤ) = ϖ ^ (1 : ℤ) * ϖ ^ (-2 : ℤ) := by rw [zpow_one]
          _ = ϖ ^ ((1 : ℤ) + (-2 : ℤ)) := (zpow_add ϖ 1 (-2)).symm
          _ = ϖ ^ (-1 : ℤ) := by norm_num
          _ = ϖ⁻¹ := zpow_neg_one ϖ
      rw [← mul_assoc, ← Units.val_mul, hunit]
    rwa [hmul] at heval
  have hψ₁_int : ∀ x ∈ 𝒪[K], ψ₁ (Multiplicative.ofAdd x) = 1 := by
    intro x hx
    rw [unitScaleAddChar_ofAdd]
    exact hψ.map_ofAdd_mem_integer (𝒪[K].mul_mem hϖ_int hx)
  have hnot_cond : ¬ HasConductorZero K ψ₁ := by
    intro hc
    obtain ⟨u, hu⟩ := hc.exists_unit_inv_uniformizer_ne_one hϖ
    apply hu
    rw [unitScaleAddChar_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
    exact hψ.map_ofAdd_mem_integer u.2
  let d : GL (Fin 2) K := diagTorus ![1, ϖ⁻¹]
  let W₁ : GL (Fin 2) K → R := fun g => unitCellWhittaker ψ (d * g)
  have hW₀ : IsSphericalWhittaker ψ (unitCellWhittaker (n := 2) (R := R) ψ) :=
    hψ.isSphericalWhittaker_unitCellWhittaker
  have hW₁ : IsSphericalWhittaker ψ₁ W₁ := by
    refine ⟨fun u g => ?_, fun g k hk => ?_⟩
    · set x : K := ((u.1 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 1
      have h01 : (0 : Fin 2) < 1 := by decide
      have hu_eq : u.1 = rootUnipotent 0 1 h01 x := by
        have hu_ut : (u : upperUnipotentSubgroup K 2) =
            ⟨rootUnipotent 0 1 h01 x, rootUnipotent_mem_upperUnipotentSubgroup 0 1 h01 x⟩ := by
          apply TauCeti.UpperUnitriangularGroup.ext
          intro i j hij
          fin_cases i
          · fin_cases j
            · exact absurd hij (lt_irrefl _)
            · simp [x]
          · fin_cases j
            · exact absurd hij (by decide)
            · exact absurd hij (lt_irrefl _)
        exact congrArg Subtype.val hu_ut
      have hd_conj : d * rootUnipotent 0 1 h01 x * d⁻¹ =
          rootUnipotent 0 1 h01 ((ϖ : K) * x) := by
        have h := TauCeti.diagGL_mul_transvectionUnit_mul_inv (i := (0 : Fin 2))
          (j := (1 : Fin 2)) h01.ne ![1, ϖ⁻¹] x
        simpa [d, diagTorus, rootUnipotent, mul_comm] using h
      have hd_comm : d * u.1 = rootUnipotent 0 1 h01 ((ϖ : K) * x) * d := by
        rw [hu_eq, ← hd_conj, mul_assoc, inv_mul_cancel, mul_one]
      let u' : upperUnipotentSubgroup K 2 :=
        ⟨rootUnipotent 0 1 h01 ((ϖ : K) * x),
          rootUnipotent_mem_upperUnipotentSubgroup 0 1 h01 ((ϖ : K) * x)⟩
      change unitCellWhittaker ψ (d * (u.1 * g)) =
        (genericUnipotentChar ψ₁ u : R) * unitCellWhittaker ψ (d * g)
      rw [← mul_assoc, hd_comm, mul_assoc, hW₀.map_unipotent_mul u' (d * g)]
      congr 1
      congr 1
      have hchar_u' : genericUnipotentChar ψ u' = ψ (Multiplicative.ofAdd ((ϖ : K) * x)) :=
        genericUnipotentChar_rootUnipotent_adjacent (n := 2) ψ (0 : Fin 1) ((ϖ : K) * x)
      have hchar_u : genericUnipotentChar ψ₁ u = ψ (Multiplicative.ofAdd ((ϖ : K) * x)) := by
        rw [genericUnipotentChar_apply, Fin.prod_univ_one]
        rfl
      rw [hchar_u', hchar_u]
    · change unitCellWhittaker ψ (d * (g * k)) = unitCellWhittaker ψ (d * g)
      rw [← mul_assoc]
      exact hW₀.map_mul_integral (d * g) hk
  have hval : W₁ (diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r))) = 1 := by
    change unitCellWhittaker ψ (d * diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r))) = 1
    have hprod : d * diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r)) = 1 := by
      dsimp only [d]
      rw [← map_mul]
      convert map_one (diagTorus (K := K) (n := 2))
      ext r
      fin_cases r
      · simp
      · simp
    rw [hprod]
    exact unitCellWhittaker_one hψ.1
  exact ⟨hψ₁_ne, hψ₁_int, hnot_cond, W₁, hW₁, hval, hval.symm ▸ one_ne_zero⟩

/-- Concrete unconditional $\mathbb{Q}_p$ spherical Whittaker function on
$\mathrm{GL}_n(\mathbb{Q}_p)$ from the identity Iwasawa cell. -/
theorem isSphericalWhittaker_padicUnitCell (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsSphericalWhittaker (padicConductorZeroChar p)
      (unitCellWhittaker (n := n) (R := ℂ) (padicConductorZeroChar p)) :=
  (hasConductorZero_padicConductorZeroChar p).isSphericalWhittaker_unitCellWhittaker

/-- The identity-cell $p$-adic Whittaker vector belongs to `sphericalWhittakerSubmodule`. -/
theorem padicUnitCell_mem_sphericalWhittakerSubmodule (p : ℕ) [Fact p.Prime] (n : ℕ) :
    unitCellWhittaker (n := n) (R := ℂ) (padicConductorZeroChar p) ∈
      sphericalWhittakerSubmodule ℚ_[p] n ℂ (padicConductorZeroChar p) :=
  isSphericalWhittaker_padicUnitCell p n

/-- Concrete unconditional $\mathbb{Q}_p$ spherical Whittaker function obtained via mirabolic
pullback from $\mathrm{GL}_{n+1}(\mathbb{Q}_p)$ to $\mathrm{GL}_n(\mathbb{Q}_p)$. -/
theorem isSphericalWhittaker_padicMirabolicPullback (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsSphericalWhittaker (padicConductorZeroChar p)
      (unitCellWhittaker (n := n + 1) (R := ℂ) (padicConductorZeroChar p) ∘
        mirabolicEmbed ℚ_[p] n) :=
  (isSphericalWhittaker_padicUnitCell p (n + 1)).comp_mirabolicEmbed

/-- End-to-end $p$-adic spherical Whittaker witness on $\mathrm{GL}_2(\mathbb{Q}_p)$: exhibits a
conductor-zero character $\psi_p$, the prime uniformizer $p \in \mathbb{Q}_p^\times$, and a
spherical Whittaker function $W_p$ with $W_p(1) = 1 \ne 0$ and $W_p(\mathrm{diag}(1, p)) = 0$. -/
theorem padic_sphericalWhittaker_witness (p : ℕ) [Fact p.Prime] :
    ∃ (ψ : Multiplicative ℚ_[p] →* ℂˣ) (ϖ : ℚ_[p]ˣ) (W : GL (Fin 2) ℚ_[p] → ℂ),
      HasConductorZero ℚ_[p] ψ ∧
        TauCeti.IsUniformizer ℚ_[p] ϖ ∧
        IsSphericalWhittaker ψ W ∧
        W 1 = 1 ∧
        W (diagTorus (fun r => ϖ ^ (![(0 : ℤ), 1] r))) = 0 := by
  let ψ := padicConductorZeroChar p
  let ϖ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hϖ : TauCeti.IsUniformizer ℚ_[p] ϖ := TauCeti.Padic.isUniformizer_natCast_self p
  let W : GL (Fin 2) ℚ_[p] → ℂ := unitCellWhittaker ψ
  have hψ : HasConductorZero ℚ_[p] ψ := hasConductorZero_padicConductorZeroChar p
  have hW : IsSphericalWhittaker ψ W := isSphericalWhittaker_padicUnitCell p 2
  have hnot_anti : ¬ Antitone (![(0 : ℤ), 1] : Fin 2 → ℤ) := by
    intro hanti
    have hle : (1 : ℤ) ≤ 0 := hanti (by decide : (0 : Fin 2) ≤ 1)
    omega
  exact ⟨ψ, ϖ, W, hψ, hϖ, hW, unitCellWhittaker_one hψ.1,
    sphericalWhittaker_eq_zero_of_not_antitone hψ hϖ hW hnot_anti⟩

end Automorphic.WhittakerSupport
