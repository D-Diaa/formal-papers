module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import PaperLib.Analysis.AnalyticOMinimality.PiecewiseSmooth
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# One-Dimensional Uniform $C^r$ Yomdin–Gromov Reparameterization

Proves the 0D and 1D uniform definable $C^r$ Yomdin–Gromov reparameterization theorems over an
arbitrary geometric o-minimal structure `Real.OMinimalStructure` under standard Lean axioms.

## Main definitions

- `PaperLib.Real.mvtDerivBound`: inductive constants $C_k$ for the 1D MVT derivative bound.

## Main results

- `PaperLib.Real.IsSmoothBoundedParam.subdivide`,
  `PaperLib.Real.OMinimalStructure.hasUniformReparameterization_of_bounded`: overlapping
  $(2K - 1)^m$ cube subdivision reducing uniform derivative bound $M \ge 1$ to $1$.
- `PaperLib.Real.abs_iteratedDeriv_le_div_pow`: MVT bound $|g^{(k)}(t)| \le C_k / t^{k - 1}$ for
  $C^r$ maps on $(0, 1)$ with $|g'| \le 1$ and monotone derivatives.
- `PaperLib.Real.iteratedDeriv_comp_pow_bounded`: uniform bound for $s \mapsto g(a s^r)$ on
  $(0, 1)$.
- `PaperLib.Real.OMinimalStructure.exists_uniform_reparam_oneDim_fun`: uniform 1D $C^r$
  reparameterization for the graph family of a definable map into $(0, 1)^n$.
- `PaperLib.Real.OMinimalStructure.exists_uniform_reparam_zeroDim`,
  `PaperLib.Real.OMinimalStructure.exists_uniform_reparam_oneDim`: 0D and 1D uniform definable
  $C^r$ reparameterization for definable families in $(0, 1)^n$.

## References

- Y. Yomdin, *Volume growth and entropy*, Israel J. Math. 57 (1987), no. 3, 285–300.
- M. Gromov, *Entropy, homology and semialgebraic geometry*, Astérisque 145–146 (1987), 225–240.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
- L. van den Dries, *Tame Topology and o-Minimal Structures*, Cambridge Univ. Press, 1998.
-/

public section

open Real Real.OMinimalStructure Set Filter Topology

namespace PaperLib.Real

/-! ### Section 1: Linear Subdivision and Scaling on `(0, 1)^m` -/

private lemma exists_overlap_subinterval {K : ℕ} (hK : 1 ≤ K) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (j : Fin (2 * K - 1)) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((j : ℕ) : ℝ) / (2 * K : ℝ) + (K : ℝ)⁻¹ * s = t := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hprod_pos : 0 < (2 * K : ℝ) * t := mul_pos (by positivity) ht.1
  have hprod_lt : (2 * K : ℝ) * t < (2 * K : ℝ) := by nlinarith [ht.2]
  let m : ℕ := Nat.floor ((2 * K : ℝ) * t)
  have hm_le : (m : ℝ) ≤ (2 * K : ℝ) * t := Nat.floor_le hprod_pos.le
  have hm_gt : (2 * K : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_lt : m < 2 * K := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have hj : ((m - 1 : ℕ) : ℝ) < (2 * K : ℝ) * t ∧ (2 * K : ℝ) * t < ((m - 1 : ℕ) : ℝ) + 2 := by
    by_cases hm0 : m = 0
    · simp only [hm0, Nat.zero_sub, Nat.cast_zero] at hm_gt ⊢; exact ⟨hprod_pos, by linarith⟩
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm0)]; push_cast
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨m - 1, by omega⟩, ((2 * K : ℝ) * t - ((m - 1 : ℕ) : ℝ)) / 2,
    ⟨by linarith, by linarith⟩, by field_simp [hKpos.ne']; ring⟩

private lemma overlapSubcube_mapsTo {K m : ℕ} (hK : 1 ≤ K) (ι : Fin m → Fin (2 * K - 1)) :
    Set.MapsTo (fun (s : Fin m → ℝ) (k : Fin m) ↦
        ((ι k : ℕ) : ℝ) / (2 * K : ℝ) + (K : ℝ)⁻¹ * s k)
      (posUnitCube m) (posUnitCube m) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  intro s hs; rw [mem_posUnitCube_iff] at hs ⊢; intro k
  have hk_cast : ((ι k : ℕ) : ℝ) ≤ (2 * K : ℝ) - 2 := by
    have hle : ((ι k : ℕ) : ℝ) ≤ ((2 * K - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * K), Nat.cast_mul, Nat.cast_ofNat] at hle; exact hle
  obtain ⟨hs0, hs1⟩ := hs k
  have h1 := div_le_div_of_nonneg_right hk_cast (by positivity : (0 : ℝ) ≤ 2 * K)
  have h2 : (K : ℝ)⁻¹ * s k < (K : ℝ)⁻¹ := by
    simpa [mul_one] using mul_lt_mul_of_pos_left hs1 (inv_pos.mpr hKpos)
  have hsum : ((2 * K : ℝ) - 2) / (2 * K : ℝ) + (K : ℝ)⁻¹ = 1 := by field_simp [hKpos.ne']; ring
  exact ⟨by positivity, by linarith⟩

private lemma isSmoothBoundedParam_comp_affine_scale {r m n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {φ : (Fin m → ℝ) → (Fin n → ℝ)} (hφ : IsSmoothBoundedParam r M φ)
    (hφ0 : ∀ x ∈ posUnitCube m, ∀ i : Fin n, |φ x i| ≤ 1)
    {a : Fin m → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hcM : c ≤ M⁻¹)
    (hmaps : Set.MapsTo (fun s : Fin m → ℝ ↦ fun k ↦ a k + c * s k)
      (posUnitCube m) (posUnitCube m)) :
    IsSmoothBoundedParam r 1 (fun s ↦ φ (fun k ↦ a k + c * s k)) := by
  obtain ⟨hφ_cd, hφ_bd⟩ := isSmoothBoundedParam_iff.mp hφ
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := c • ContinuousLinearMap.id ℝ (Fin m → ℝ)
  have hL : ∀ s : Fin m → ℝ, a + L s = fun k ↦ a k + c * s k := fun s ↦ by ext k; simp [L]
  refine isSmoothBoundedParam_iff.mpr ⟨?_, fun j hj x hx i ↦ ?_⟩
  · rw [show (fun s : Fin m → ℝ ↦ φ (fun k ↦ a k + c * s k)) = φ ∘ (fun s ↦ a + L s) from
      funext fun s ↦ by simp [hL]]
    exact hφ_cd.comp ((contDiff_const.add L.contDiff).of_le le_top).contDiffOn
      (by simpa [hL] using hmaps)
  · cases j with
    | zero => simpa [iteratedFDeriv_zero_eq_comp] using hφ0 _ (hmaps hx) i
    | succ k =>
      have ho : IsOpen ((fun z : Fin m → ℝ ↦ a + z) ⁻¹' posUnitCube m) :=
        (isOpen_posUnitCube m).preimage (continuous_const.add continuous_id)
      have hop : IsOpen (L ⁻¹' ((fun z ↦ a + z) ⁻¹' posUnitCube m)) := ho.preimage L.continuous
      have hLx : L x ∈ (fun z : Fin m → ℝ ↦ a + z) ⁻¹' posUnitCube m := by simpa [hL] using hmaps hx
      have hsc : ContDiffOn ℝ (r : WithTop ℕ∞) (fun z ↦ φ (a + z) i)
          ((fun z ↦ a + z) ⁻¹' posUnitCube m) :=
        (contDiffOn_pi.mp hφ_cd i).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz ↦ hz
      rw [show (fun s : Fin m → ℝ ↦ φ (fun q ↦ a q + c * s q) i) = ((fun z ↦ φ (a + z) i) ∘ L)
          from funext fun s ↦ by simp [hL],
        ← iteratedFDerivWithin_of_isOpen (k + 1) hop hLx,
        L.iteratedFDerivWithin_comp_right hsc ho.uniqueDiffOn hop.uniqueDiffOn hLx
          (by exact_mod_cast hj),
        iteratedFDerivWithin_of_isOpen (k + 1) ho hLx,
        iteratedFDeriv_comp_add_left (f := fun u ↦ φ u i) (k + 1) a (L x)]
      have hLn : ‖L‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc0 fun s ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg hc0]
      have hpow : ∏ _ : Fin (k + 1), ‖L‖ ≤ c := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (pow_le_pow_left₀ (norm_nonneg L) hLn (k + 1)).trans (by
          rw [pow_succ']
          simpa [mul_one] using mul_le_mul_of_nonneg_left
            (pow_le_one₀ hc0 (hcM.trans (inv_le_one_of_one_le₀ hM))) hc0)
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul (by simpa [hL] using hφ_bd (k + 1) hj (fun q ↦ a q + c * x q) (hmaps hx) i)
          hpow (Finset.prod_nonneg fun _ _ ↦ norm_nonneg L) (by linarith)).trans
          ((mul_le_mul_of_nonneg_left hcM (by linarith)).trans_eq (mul_inv_cancel₀ (by linarith))))

/-- **Linear subdivision and scaling**: if $\phi : (0, 1)^m \to \mathbb{R}^n$ is $C^r$-bounded with
bound $M \ge 1$ and satisfies $|\phi(x)_i| \le 1$ on $(0, 1)^m$, then subdividing $(0, 1)^m$ into
$(2K - 1)^m$ overlapping open subcubes of side $1 / K$ ($K = \lceil M \rceil$) yields affine maps
$\alpha_\iota : (0, 1)^m \to (0, 1)^m$ covering $(0, 1)^m$ such that every $\phi \circ \alpha_\iota$
is $C^r$-bounded with bound $1$. -/
theorem IsSmoothBoundedParam.subdivide {r m n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    {φ : (Fin m → ℝ) → (Fin n → ℝ)} (hφ : IsSmoothBoundedParam r M φ)
    (hφ0 : ∀ x ∈ posUnitCube m, ∀ i : Fin n, |φ x i| ≤ 1) :
    let K : ℕ := Nat.ceil M
    let α : (Fin m → Fin (2 * K - 1)) → (Fin m → ℝ) → (Fin m → ℝ) :=
      fun ι s k ↦ ((ι k : ℕ) : ℝ) / (2 * K : ℝ) + (K : ℝ)⁻¹ * s k
    (∀ ι, Set.MapsTo (α ι) (posUnitCube m) (posUnitCube m)) ∧
    (∀ ι, IsSmoothBoundedParam r 1 (φ ∘ α ι)) ∧
    (∀ t ∈ posUnitCube m, ∃ ι, ∃ s ∈ posUnitCube m, α ι s = t) := by
  intro K α
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle := Nat.le_ceil M; simp only [K, h0, Nat.cast_zero] at hle; linarith
  refine ⟨fun ι ↦ overlapSubcube_mapsTo hK1 ι, fun ι ↦
    isSmoothBoundedParam_comp_affine_scale hM hφ hφ0 (inv_nonneg.mpr (Nat.cast_nonneg K))
      (inv_anti₀ (by linarith) (Nat.le_ceil M)) (overlapSubcube_mapsTo hK1 ι), fun t ht ↦ ?_⟩
  choose ι s hs heq using
    fun k : Fin m ↦ exists_overlap_subinterval hK1 (mem_posUnitCube_iff.mp ht k)
  exact ⟨ι, s, mem_posUnitCube_iff.mpr hs, funext heq⟩

namespace OMinimalStructure

private lemma splitLeft_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (a : Fin p) :
    splitLeft z a = z (Fin.castAdd n a) := rfl

private lemma splitRight_apply {p n : ℕ} (z : Fin (p + n) → ℝ) (b : Fin n) :
    splitRight z b = z (Fin.natAdd p b) := rfl

/-- Monotonicity of `HasUniformReparameterization` in the differentiability order `r`. -/
theorem HasUniformReparameterization.of_le {D : OMinimalStructure} {r₁ r₂ m p n : ℕ}
    {X : Set (Fin (p + n) → ℝ)} (h : HasUniformReparameterization D r₂ m X) (hle : r₁ ≤ r₂) :
    HasUniformReparameterization D r₁ m X :=
  let ⟨K, P, Φ, hP, hΦ, hbd, hcov⟩ := hasUniformReparameterization_iff.mp h
  hasUniformReparameterization_iff.mpr
    ⟨K, P, Φ, hP, hΦ, fun j w hw ↦ ⟨(hbd j w hw).1.of_le hle, (hbd j w hw).2⟩, hcov⟩

/-- `HasUniformReparameterization` is invariant under set equality. -/
theorem HasUniformReparameterization.of_eq {D : OMinimalStructure} {r m p n : ℕ}
    {X Y : Set (Fin (p + n) → ℝ)} (h : HasUniformReparameterization D r m X) (hXY : X = Y) :
    HasUniformReparameterization D r m Y := hXY ▸ h

/-- The empty family admits a uniform definable $C^r$ $m$-reparameterization. -/
theorem HasUniformReparameterization.empty (D : OMinimalStructure) (r m p n : ℕ) :
    HasUniformReparameterization D r m (∅ : Set (Fin (p + n) → ℝ)) :=
  hasUniformReparameterization_iff.mpr
    ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun _ _ hy ↦ False.elim hy⟩

/-- Finite union closure of `HasUniformReparameterization`. -/
theorem HasUniformReparameterization.union {D : OMinimalStructure} {r m p n : ℕ}
    {X₁ X₂ : Set (Fin (p + n) → ℝ)} (h₁ : HasUniformReparameterization D r m X₁)
    (h₂ : HasUniformReparameterization D r m X₂) :
    HasUniformReparameterization D r m (X₁ ∪ X₂) := by
  obtain ⟨K₁, P₁, Φ₁, hP₁, hΦ₁, hbd₁, hcov₁⟩ := hasUniformReparameterization_iff.mp h₁
  obtain ⟨K₂, P₂, Φ₂, hP₂, hΦ₂, hbd₂, hcov₂⟩ := hasUniformReparameterization_iff.mp h₂
  refine hasUniformReparameterization_iff.mpr
    ⟨K₁ + K₂, Fin.addCases P₁ P₂, Fin.addCases Φ₁ Φ₂,
      Fin.addCases (fun i ↦ by simpa using hP₁ i) (fun i ↦ by simpa using hP₂ i),
      Fin.addCases (fun i ↦ by simpa using hΦ₁ i) (fun i ↦ by simpa using hΦ₂ i),
      fun j w hw ↦ Fin.addCases
        (fun i hw' ↦ by simp only [Fin.addCases_left] at hw' ⊢
                        exact ⟨(hbd₁ i w hw').1, (hbd₁ i w hw').2.mono_right fun _ ↦ Or.inl⟩)
        (fun i hw' ↦ by simp only [Fin.addCases_right] at hw' ⊢
                        exact ⟨(hbd₂ i w hw').1, (hbd₂ i w hw').2.mono_right fun _ ↦ Or.inr⟩) j hw,
      fun w y hy ↦ hy.elim (fun hy₁ ↦ let ⟨i, hiw, t, ht, he⟩ := Set.mem_iUnion₂.mp (hcov₁ w hy₁)
        Set.mem_iUnion₂.mpr ⟨Fin.castAdd K₂ i, by simpa using hiw, t, ht, by simpa using he⟩)
        (fun hy₂ ↦ let ⟨i, hiw, t, ht, he⟩ := Set.mem_iUnion₂.mp (hcov₂ w hy₂)
          Set.mem_iUnion₂.mpr ⟨Fin.natAdd K₁ i, by simpa using hiw, t, ht, by simpa using he⟩)⟩

/-- Finset-indexed union closure of `HasUniformReparameterization`. -/
theorem HasUniformReparameterization.biUnion_finset {D : OMinimalStructure} {ι : Type*}
    {r m p n : ℕ} (s : Finset ι) {F : ι → Set (Fin (p + n) → ℝ)}
    (hF : ∀ i ∈ s, HasUniformReparameterization D r m (F i)) :
    HasUniformReparameterization D r m (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (HasUniformReparameterization.empty D r m p n).of_eq (by simp)
  | insert i s _ ih =>
    exact ((hF i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))).of_eq (by
      ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop,
        exists_eq_or_imp])

/-- Monotonicity of `HasUniformReparameterization` in the parameter dimension `m`. -/
theorem HasUniformReparameterization.mono_dim {D : OMinimalStructure} {r m₁ m₂ p n : ℕ}
    {X : Set (Fin (p + n) → ℝ)} (h : HasUniformReparameterization D r m₁ X) (hm : m₁ ≤ m₂) :
    HasUniformReparameterization D r m₂ X := by
  obtain ⟨K, P, Φ, hP, hΦ, hbd, hcov⟩ := hasUniformReparameterization_iff.mp h
  let σ : Fin m₁ → Fin m₂ := Fin.castLE hm
  let projMap : (Fin (p + m₂) → ℝ) → (Fin (p + m₁) → ℝ) :=
    fun z ↦ Fin.append (splitLeft z) (fun k ↦ splitRight z (σ k))
  refine hasUniformReparameterization_iff.mpr
    ⟨K, P, fun j z ↦ Φ j (projMap z), hP, fun j ↦ ?_, fun j w hw ↦ ?_, fun w y hy ↦ ?_⟩
  · have hdom₂ : D.IsDefinable {z : Fin (p + m₂) → ℝ |
        (fun a ↦ z (Fin.castAdd m₂ a)) ∈ P j ∧ (fun b ↦ z (Fin.natAdd p b)) ∈ posUnitCube m₂} :=
      (hP j).preimage_splitLeft.inter (isDefinable_posUnitCube D m₂).preimage_splitRight
    exact (hΦ j).comp ⟨hdom₂, fun k ↦ Fin.addCases
      (fun a ↦ (IsDefinableFun.proj hdom₂ (Fin.castAdd m₂ a)).congr fun _ _ ↦ by
        simp [projMap, Fin.append_left, splitLeft_apply])
      (fun b ↦ (IsDefinableFun.proj hdom₂ (Fin.natAdd p (σ b))).congr fun _ _ ↦ by
        simp [projMap, Fin.append_right, splitRight_apply]) k⟩ fun z hz ↦
      ⟨by simpa [projMap, Fin.append_left, splitLeft_apply] using hz.1,
        mem_posUnitCube_iff.mpr fun b ↦ by
          simpa [projMap, Fin.append_right, splitRight_apply] using
            (mem_posUnitCube_iff.mp hz.2) (σ b)⟩
  · rw [show (fun t : Fin m₂ → ℝ ↦ Φ j (projMap (Fin.append w t))) =
        (fun t ↦ Φ j (Fin.append w (fun k ↦ t (σ k)))) from
      funext fun t ↦ by simp [projMap, splitLeft_append, splitRight_append]]
    exact ⟨(hbd j w hw).1.comp_proj σ, fun t ht ↦
      (hbd j w hw).2 (mem_posUnitCube_iff.mpr fun k ↦ (mem_posUnitCube_iff.mp ht) (σ k))⟩
  · obtain ⟨j, hjw, u, hu, hju⟩ := Set.mem_iUnion₂.mp (hcov w hy)
    let t : Fin m₂ → ℝ := fun k ↦ if h : k.1 < m₁ then u ⟨k.1, h⟩ else 1 / 2
    refine Set.mem_iUnion₂.mpr ⟨j, hjw, t, mem_posUnitCube_iff.mpr fun k ↦ by
      dsimp only [t]; split_ifs with hk
      · exact (mem_posUnitCube_iff.mp hu) ⟨k.1, hk⟩
      · norm_num, ?_⟩
    simpa [projMap, splitLeft_append, splitRight_append,
      show (fun k : Fin m₁ ↦ t (σ k)) = u from funext fun k ↦ by simp [t, σ, k.2]] using hju

/-- **Upgrading a uniform derivative bound $M$ to bound $1$**: if a definable family
$X \subseteq \mathbb{R}^{p + n}$ with fibers contained in $[-1, 1]^n$ admits a uniform definable
$C^r$ $m$-reparameterization with uniform derivative bound $M$, then it admits a uniform definable
$C^r$ $m$-reparameterization with bound $1$. -/
theorem hasUniformReparameterization_of_bounded {D : OMinimalStructure} {r m p n : ℕ} {M : ℝ}
    {X : Set (Fin (p + n) → ℝ)}
    (hX_bd : ∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → ∀ i : Fin n, |y i| ≤ 1)
    (K : ℕ) (P : Fin K → Set (Fin p → ℝ)) (Φ : Fin K → (Fin (p + m) → ℝ) → (Fin n → ℝ))
    (hP : ∀ j : Fin K, D.IsDefinable (P j))
    (hΦ : ∀ j : Fin K, D.IsDefinableMap {z : Fin (p + m) → ℝ |
      (fun a : Fin p ↦ z (Fin.castAdd m a)) ∈ P j ∧
        (fun b : Fin m ↦ z (Fin.natAdd p b)) ∈ posUnitCube m} (Φ j))
    (hbd : ∀ (j : Fin K) (w : Fin p → ℝ), w ∈ P j →
      IsSmoothBoundedParam r M (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) ∧
        Set.MapsTo (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) (posUnitCube m)
          {y : Fin n → ℝ | Fin.append w y ∈ X})
    (hcov : ∀ w : Fin p → ℝ, {y : Fin n → ℝ | Fin.append w y ∈ X} ⊆
      ⋃ (j : Fin K) (_ : w ∈ P j), (fun t : Fin m → ℝ ↦ Φ j (Fin.append w t)) '' posUnitCube m) :
    HasUniformReparameterization D r m X := by
  classical
  let M' : ℝ := max M 1; let N : ℕ := Nat.ceil M'
  have hM' : 1 ≤ M' := le_max_right M 1
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle := Nat.le_ceil M'; simp only [N, h0, Nat.cast_zero] at hle; linarith
  let α : (Fin m → Fin (2 * N - 1)) → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun ι s k ↦ ((ι k : ℕ) : ℝ) / (2 * N : ℝ) + (N : ℝ)⁻¹ * s k
  let e := Fintype.equivFin (Fin K × (Fin m → Fin (2 * N - 1)))
  let Φ' : Fin _ → (Fin (p + m) → ℝ) → (Fin n → ℝ) := fun idx z ↦
    Φ (e.symm idx).1 (Fin.append (splitLeft z) (α (e.symm idx).2 (splitRight z)))
  have hsub := fun (j : Fin K) (w : Fin p → ℝ) (hw : w ∈ P j) ↦
    ((hbd j w hw).1.mono_bound (le_max_left M 1)).subdivide hM'
      (fun t ht i ↦ hX_bd w _ ((hbd j w hw).2 ht) i)
  refine hasUniformReparameterization_iff.mpr
    ⟨_, fun idx ↦ P (e.symm idx).1, Φ', fun idx ↦ hP (e.symm idx).1, fun idx ↦ ?_,
      fun idx w hw ↦ ?_, fun w y hy ↦ ?_⟩
  · let j := (e.symm idx).1; let ι := (e.symm idx).2
    have hdom : D.IsDefinable {z : Fin (p + m) → ℝ |
        (fun a ↦ z (Fin.castAdd m a)) ∈ P j ∧ (fun b ↦ z (Fin.natAdd p b)) ∈ posUnitCube m} :=
      (hP j).preimage_splitLeft.inter (isDefinable_posUnitCube D m).preimage_splitRight
    exact (hΦ j).comp ⟨hdom, fun k ↦ Fin.addCases
      (fun a ↦ (IsDefinableFun.proj hdom (Fin.castAdd m a)).congr fun _ _ ↦ by
        simp [Fin.append_left, splitLeft_apply])
      (fun b ↦ ((IsDefinableFun.const hdom (((ι b : ℕ) : ℝ) / (2 * N : ℝ))).add
        ((IsDefinableFun.const hdom (N : ℝ)⁻¹).mul
          (IsDefinableFun.proj hdom (Fin.natAdd p b)))).congr fun _ _ ↦ by
        simp [α, ι, Fin.append_right, splitRight_apply]) k⟩ fun z hz ↦
      ⟨by simpa [Fin.append_left, splitLeft_apply] using hz.1, by
        rw [show (fun b ↦ (Fin.append (splitLeft z) (α ι (splitRight z))) (Fin.natAdd p b)) =
          α ι (splitRight z) from funext fun b ↦ by simp [Fin.append_right]]
        exact overlapSubcube_mapsTo hN1 ι hz.2⟩
  · let j := (e.symm idx).1; let ι := (e.symm idx).2
    rw [show (fun t : Fin m → ℝ ↦ Φ' idx (Fin.append w t)) =
        ((fun t ↦ Φ j (Fin.append w t)) ∘ α ι) from
      funext fun t ↦ by simp [Φ', j, ι, splitLeft_append, splitRight_append]]
    exact ⟨(hsub j w hw).2.1 ι, (hbd j w hw).2.comp ((hsub j w hw).1 ι)⟩
  · obtain ⟨j, hjw, t, ht, hjt⟩ := Set.mem_iUnion₂.mp (hcov w hy)
    obtain ⟨ι, s, hs, hst⟩ := (hsub j w hjw).2.2 t ht
    exact Set.mem_iUnion₂.mpr ⟨e (j, ι), by simpa using hjw, s, hs,
      by dsimp only [Φ']; rw [Equiv.symm_apply_apply, splitLeft_append, splitRight_append]
         exact (congrArg (fun u ↦ Φ j (Fin.append w u)) hst).trans hjt⟩

end OMinimalStructure

/-! ### Section 2: One-Dimensional MVT Monotone-Derivative Bound -/

/-- Explicit inductive constant $C_k$ for the 1D MVT bound $|g^{(k)}(t)| \le C_k / t^{k - 1}$. -/
def mvtDerivBound : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => 4 * (2 : ℝ) ^ (k + 1) * mvtDerivBound (k + 1)

/-- `mvtDerivBound` at `0`. -/
@[simp] theorem mvtDerivBound_zero : mvtDerivBound 0 = 1 := by rfl

/-- `mvtDerivBound` at `1`. -/
@[simp] theorem mvtDerivBound_one : mvtDerivBound 1 = 1 := by rfl

/-- `mvtDerivBound` recurrence for `k + 2`. -/
@[simp] theorem mvtDerivBound_add_two (k : ℕ) :
    mvtDerivBound (k + 2) = 4 * (2 : ℝ) ^ (k + 1) * mvtDerivBound (k + 1) := by rfl

/-- `mvtDerivBound k ≥ 1` for all `k`. -/
theorem one_le_mvtDerivBound : ∀ k : ℕ, 1 ≤ mvtDerivBound k
  | 0 | 1 => by simp
  | k + 2 => by
    rw [mvtDerivBound_add_two]
    nlinarith [one_le_mvtDerivBound (k + 1), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k + 1)]

/-- `mvtDerivBound` is monotone in `k`. -/
theorem monotone_mvtDerivBound : Monotone mvtDerivBound :=
  monotone_nat_of_le_succ fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [mvtDerivBound_add_two]
      nlinarith [one_le_mvtDerivBound (m + 1), one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m + 1)]

private lemma contDiffOn_iteratedDeriv_of_isOpen {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℝ} :
    ∀ k m : ℕ, ContDiffOn ℝ ((k + m : ℕ) : WithTop ℕ∞) g s →
      ContDiffOn ℝ (m : WithTop ℕ∞) (iteratedDeriv k g) s
  | 0, m, hg => by simpa [iteratedDeriv_zero] using hg
  | k + 1, m, hg => by
    have h1 := contDiffOn_iteratedDeriv_of_isOpen hs k (m + 1)
      (by rwa [show k + (m + 1) = k + 1 + m by omega])
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs.uniqueDiffOn] at h1
    rw [iteratedDeriv_succ]; exact h1.2.2.congr fun x hx ↦ (derivWithin_of_isOpen hs hx).symm

private lemma hasDerivAt_iteratedDeriv_of_isOpen {s : Set ℝ} (hs : IsOpen s) {r k : ℕ}
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (r : WithTop ℕ∞) g s) (hkr : k < r) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
  have hcd : ContDiffOn ℝ (1 : WithTop ℕ∞) (iteratedDeriv k g) s := by
    simpa only [Nat.cast_one] using
      contDiffOn_iteratedDeriv_of_isOpen hs k 1 (hg.of_le (by exact_mod_cast hkr))
  rw [iteratedDeriv_succ]
  exact ((hcd.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt

private lemma abs_le_max_of_monotone_or_antitone {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : MonotoneOn f s ∨ AntitoneOn f s) {x₁ t x₂ : ℝ}
    (hx₁ : x₁ ∈ s) (ht : t ∈ s) (hx₂ : x₂ ∈ s) (h1 : x₁ ≤ t) (h2 : t ≤ x₂) :
    |f t| ≤ max |f x₁| |f x₂| := by
  rw [abs_le]; rcases hmono with hm | ha
  · exact ⟨by linarith [hm hx₁ ht h1, neg_abs_le (f x₁), le_max_left |f x₁| |f x₂|],
      by linarith [hm ht hx₂ h2, le_abs_self (f x₂), le_max_right |f x₁| |f x₂|]⟩
  · exact ⟨by linarith [ha ht hx₂ h2, neg_abs_le (f x₂), le_max_right |f x₁| |f x₂|],
      by linarith [ha hx₁ ht h1, le_abs_self (f x₁), le_max_left |f x₁| |f x₂|]⟩

/-- **1D MVT Monotone-Derivative Bound**: if $g$ is $C^r$ on $(0, 1)$, satisfies
$|g'(t)| \le 1$ on $(0, 1)$, and every derivative $g^{(k)}$ ($1 \le k \le r$) is monotone
(increasing or decreasing) on $(0, 1)$, then for all $1 \le k \le r$ and all
$t \in (0, 2^{-(k - 1)})$, $|g^{(k)}(t)| \le \mathrm{mvtDerivBound}(k) / t^{k - 1}$. -/
theorem abs_iteratedDeriv_le_div_pow {r : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (r : WithTop ℕ∞) g (Set.Ioo (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv g t| ≤ 1)
    (hmono : ∀ k : ℕ, 1 ≤ k → k ≤ r →
      MonotoneOn (iteratedDeriv k g) (Set.Ioo (0 : ℝ) 1) ∨
        AntitoneOn (iteratedDeriv k g) (Set.Ioo (0 : ℝ) 1)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ t ∈ Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ (k - 1)),
      |iteratedDeriv k g t| ≤ mvtDerivBound k / t ^ (k - 1) := by
  intro k hk1 hkr
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro t ht
      simpa only [zero_add, Nat.sub_self, pow_zero, mvtDerivBound_one, div_one,
        iteratedDeriv_one] using hderiv t (by simpa using ht)
    | succ m =>
      have ih' := ih (Nat.succ_pos m) (Nat.le_of_succ_le hkr)
      intro t ht; simp only [Nat.add_sub_cancel] at ih' ht
      have ht_pos : 0 < t := ht.1
      have hpow_le : (2⁻¹ : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2t_lt : 2 * t < (2⁻¹ : ℝ) ^ m := by
        have h : 2 * (2⁻¹ : ℝ) ^ (m + 1) = (2⁻¹ : ℝ) ^ m := by rw [pow_succ']; ring
        linarith [ht.2]
      have hf_cd : ContDiffOn ℝ (1 : WithTop ℕ∞) (iteratedDeriv (m + 1) g) (Set.Ioo (0 : ℝ) 1) := by
        simpa only [Nat.cast_one] using contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo (m + 1) 1
          (hg.of_le (by exact_mod_cast hkr))
      have hmvt : ∀ {u v : ℝ}, u < v → Set.Icc u v ⊆ Set.Ioo (0 : ℝ) 1 →
          ∃ ξ ∈ Set.Ioo u v, iteratedDeriv (m + 2) g ξ =
            (iteratedDeriv (m + 1) g v - iteratedDeriv (m + 1) g u) / (v - u) :=
        fun huv hsub ↦ exists_hasDerivAt_eq_slope _ _ huv (hf_cd.continuousOn.mono hsub)
          fun x hx ↦ hasDerivAt_iteratedDeriv_of_isOpen isOpen_Ioo hg (by omega)
            (hsub (Set.Ioo_subset_Icc_self hx))
      have hIcc1 : Set.Icc (t / 2) t ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hIcc2 : Set.Icc t (2 * t) ⊆ Set.Ioo (0 : ℝ) 1 :=
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := hmvt (by linarith) hIcc1
      obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := hmvt (by linarith) hIcc2
      have hCpos : 0 < mvtDerivBound (m + 1) := by linarith [one_le_mvtDerivBound (m + 1)]
      have hbd_t := ih' t ⟨ht_pos, by linarith⟩
      have hbd_t2 := ih' (t / 2) ⟨by linarith, by linarith⟩
      have hbd_2t := ih' (2 * t) ⟨by linarith, h2t_lt⟩
      have hξ₁_bd : |iteratedDeriv (m + 2) g ξ₁| ≤ mvtDerivBound (m + 2) / t ^ (m + 1) := by
        rw [hξ₁_eq, abs_div, abs_of_pos (by linarith : 0 < t - t / 2),
          show t - t / 2 = t / 2 by ring]
        refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hbd_t hbd_t2))
          (by positivity : (0 : ℝ) ≤ t / 2)).trans ?_
        rw [show (mvtDerivBound (m + 1) / t ^ m + mvtDerivBound (m + 1) / (t / 2) ^ m) / (t / 2) =
            2 * (1 + (2 : ℝ) ^ m) * mvtDerivBound (m + 1) / t ^ (m + 1) by
          rw [div_pow, pow_succ]; field_simp [ht_pos.ne'], mvtDerivBound_add_two]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by rw [pow_succ']; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)])
          hCpos.le) (pow_nonneg ht_pos.le _)
      have hξ₂_bd : |iteratedDeriv (m + 2) g ξ₂| ≤ mvtDerivBound (m + 2) / t ^ (m + 1) := by
        rw [hξ₂_eq, abs_div, abs_of_pos (by linarith : 0 < 2 * t - t),
          show 2 * t - t = t by ring]
        have h2t_le : mvtDerivBound (m + 1) / (2 * t) ^ m ≤ mvtDerivBound (m + 1) / t ^ m :=
          div_le_div_of_nonneg_left hCpos.le (pow_pos ht_pos m)
            (pow_le_pow_left₀ ht_pos.le (by linarith) m)
        refine (div_le_div_of_nonneg_right (((abs_sub _ _).trans
          (add_le_add (hbd_2t.trans h2t_le) hbd_t)).trans_eq
          (show _ = 2 * mvtDerivBound (m + 1) / t ^ m by ring)) ht_pos.le).trans ?_
        rw [div_div, ← pow_succ, mvtDerivBound_add_two]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m + 1)]) hCpos.le)
          (pow_nonneg ht_pos.le _)
      exact (abs_le_max_of_monotone_or_antitone (hmono (m + 2) (by omega) hkr)
        (hIcc1 (Set.Ioo_subset_Icc_self hξ₁_mem)) ⟨ht_pos, by linarith⟩
        (hIcc2 (Set.Ioo_subset_Icc_self hξ₂_mem)) hξ₁_mem.2.le hξ₂_mem.1.le).trans
        (max_le hξ₁_bd hξ₂_bd)

/-! ### Section 3: Power Substitution `t = a * s^r` and Three-Piece Uniform Bound -/

private def powerChainCoeff (r : ℕ) (a : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 1 then a * (r : ℝ) else 0
  | j + 2, k =>
      ((k * r - (j + 1) : ℕ) : ℝ) * powerChainCoeff r a (j + 1) k +
        if 1 ≤ k then a * (r : ℝ) * powerChainCoeff r a (j + 1) (k - 1) else 0

private lemma powerChainCoeff_zero_right (r : ℕ) (a : ℝ) :
    ∀ n : ℕ, powerChainCoeff r a n 0 = 0
  | 0 => rfl
  | 1 => by simp [powerChainCoeff]
  | j + 2 => by simp [powerChainCoeff, powerChainCoeff_zero_right r a (j + 1)]

private lemma powerChainCoeff_eq_zero_of_lt (r : ℕ) (a : ℝ) :
    ∀ n k : ℕ, n < k → powerChainCoeff r a n k = 0
  | 0, _, _ => rfl
  | 1, k, hk => by simp [powerChainCoeff, show k ≠ 1 by omega]
  | j + 2, k, hk => by
    simp [powerChainCoeff, powerChainCoeff_eq_zero_of_lt r a (j + 1) k (by omega),
      powerChainCoeff_eq_zero_of_lt r a (j + 1) (k - 1) (by omega)]

private lemma iteratedDeriv_comp_mul_pow {r : ℕ} (hr : 1 ≤ r) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (r : WithTop ℕ∞) g (Set.Ioo (0 : ℝ) 1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv j (fun u : ℝ ↦ g (a * u ^ r)) s =
        ∑ k ∈ Finset.Icc 1 j,
          powerChainCoeff r a j k * iteratedDeriv k g (a * s ^ r) * s ^ (k * r - j) := by
  have hmaps : ∀ u ∈ Set.Ioo (0 : ℝ) 1, a * u ^ r ∈ Set.Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨mul_pos ha0 (pow_pos hu.1 r), by nlinarith [pow_lt_one₀ hu.1.le hu.2 (by omega : r ≠ 0)]⟩
  have hinner : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ a * u ^ r) (a * (r : ℝ) * s ^ (r - 1)) s :=
    fun s ↦ by simpa [mul_assoc] using (hasDerivAt_pow r s).const_mul a
  intro j hj1 hjr
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      intro s hs
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, powerChainCoeff, ↓reduceIte,
        one_mul, iteratedDeriv_one]
      have hg0 : HasDerivAt g (deriv g (a * s ^ r)) (a * s ^ r) := by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using
          hasDerivAt_iteratedDeriv_of_isOpen isOpen_Ioo hg hr (hmaps s hs)
      rw [show (fun u : ℝ ↦ g (a * u ^ r)) = g ∘ fun u ↦ a * u ^ r from rfl,
        (hg0.comp s (hinner s)).deriv]; ring
    | succ m =>
      have ih' := ih (by omega) (by omega)
      intro s hs; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv (m + 1) (fun u : ℝ ↦ g (a * u ^ r)) =ᶠ[𝓝 s]
          fun u : ℝ ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
            powerChainCoeff r a (m + 1) k * iteratedDeriv k g (a * u ^ r) *
              u ^ (k * r - (m + 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu; exact ih' u hu
      rw [hev.deriv_eq]
      have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
          HasDerivAt
            (fun u : ℝ ↦ powerChainCoeff r a (m + 1) k * iteratedDeriv k g (a * u ^ r) *
              u ^ (k * r - (m + 1)))
            (a * (r : ℝ) * powerChainCoeff r a (m + 1) k *
                iteratedDeriv (k + 1) g (a * s ^ r) * s ^ ((k + 1) * r - (m + 2)) +
              ((k * r - (m + 1) : ℕ) : ℝ) * powerChainCoeff r a (m + 1) k *
                iteratedDeriv k g (a * s ^ r) * s ^ (k * r - (m + 2))) s := by
        intro k hk; obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        have hd1 : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k g (a * u ^ r))
            (iteratedDeriv (k + 1) g (a * s ^ r) * (a * (r : ℝ) * s ^ (r - 1))) s := by
          simpa only [Function.comp_def] using
            (hasDerivAt_iteratedDeriv_of_isOpen isOpen_Ioo hg (by omega) (hmaps s hs)).comp s
              (hinner s)
        have hkr_ge : m + 2 ≤ k * r := by
          have : 1 * r ≤ k * r := Nat.mul_le_mul_right r hk1; omega
        convert (hd1.const_mul (powerChainCoeff r a (m + 1) k)).mul
          (hasDerivAt_pow (k * r - (m + 1)) s) using 1
        rw [show k * r - (m + 1) - 1 = k * r - (m + 2) by omega,
          show (k + 1) * r - (m + 2) = (r - 1) + (k * r - (m + 1)) by
            rw [Nat.add_mul, one_mul]; omega, pow_add]; ring
      rw [(HasDerivAt.fun_sum hterm).deriv, Finset.sum_add_distrib]
      have hshift :
          ∑ k ∈ Finset.Icc 1 (m + 1), a * (r : ℝ) * powerChainCoeff r a (m + 1) k *
              iteratedDeriv (k + 1) g (a * s ^ r) * s ^ ((k + 1) * r - (m + 2)) =
          ∑ k ∈ Finset.Icc 1 (m + 2),
            (if 1 ≤ k then a * (r : ℝ) * powerChainCoeff r a (m + 1) (k - 1) else 0) *
              iteratedDeriv k g (a * s ^ r) * s ^ (k * r - (m + 2)) := by
        rw [show Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) from by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        simp only [le_refl, ↓reduceIte, Nat.sub_self, powerChainCoeff_zero_right, mul_zero,
          zero_mul, zero_add]
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega,
            by simp only [Finset.mem_Icc] at hk; omega⟩)
          (fun k _ ↦ by simp [show 1 ≤ k + 1 by omega])
      have hext :
          ∑ k ∈ Finset.Icc 1 (m + 1), ((k * r - (m + 1) : ℕ) : ℝ) * powerChainCoeff r a (m + 1) k *
              iteratedDeriv k g (a * s ^ r) * s ^ (k * r - (m + 2)) =
          ∑ k ∈ Finset.Icc 1 (m + 2), ((k * r - (m + 1) : ℕ) : ℝ) * powerChainCoeff r a (m + 1) k *
              iteratedDeriv k g (a * s ^ r) * s ^ (k * r - (m + 2)) := by
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) from by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp),
          powerChainCoeff_eq_zero_of_lt r a (m + 1) (m + 2) (by omega)]; simp
      rw [hshift, hext, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [powerChainCoeff]; ring

/-- **1D Power Substitution Derivative Bound**: for any $r \ge 1$, $0 < a \le 2^{-(r - 1)}$, and
$C \ge 1$, there exists a uniform constant $M \ge 1$ (independent of $g$) such that every $C^r$
function $g$ on $(0, 1)$ satisfying $|g^{(k)}(t)| \le C / t^{k - 1}$ on $(0, 2^{-(r - 1)})$ for
$1 \le k \le r$ pulls back along $s \mapsto a s^r$ to a $C^r$ function on $(0, 1)$ with
$|(g(a s^r))^{(j)}| \le M$ for all $1 \le j \le r$ and $s \in (0, 1)$. -/
theorem iteratedDeriv_comp_pow_bounded {r : ℕ} (hr : 1 ≤ r) {a C : ℝ}
    (ha0 : 0 < a) (ha_le : a ≤ (2⁻¹ : ℝ) ^ (r - 1)) (hC : 1 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ g : ℝ → ℝ,
        ContDiffOn ℝ (r : WithTop ℕ∞) g (Set.Ioo (0 : ℝ) 1) →
        (∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ t ∈ Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ (r - 1)),
          |iteratedDeriv k g t| ≤ C / t ^ (k - 1)) →
        ContDiffOn ℝ (r : WithTop ℕ∞) (fun s : ℝ ↦ g (a * s ^ r)) (Set.Ioo (0 : ℝ) 1) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            |iteratedDeriv j (fun u : ℝ ↦ g (a * u ^ r)) s| ≤ M := by
  let term : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.Icc 1 j, |powerChainCoeff r a j k| * (C / a ^ (k - 1))
  let M : ℝ := max 1 (∑ j ∈ Finset.Icc 1 r, term j)
  have ha1 : a ≤ 1 := ha_le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨M, le_max_left _ _, fun g hg hbd ↦ ?_⟩
  have hmaps_s : Set.MapsTo (fun s : ℝ ↦ a * s ^ r)
      (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ (r - 1))) := fun s hs ↦
    ⟨mul_pos ha0 (pow_pos hs.1 r), by nlinarith [pow_lt_one₀ hs.1.le hs.2 (by omega : r ≠ 0)]⟩
  have hmaps : Set.MapsTo (fun s : ℝ ↦ a * s ^ r) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) :=
    fun s hs ↦ ⟨(hmaps_s hs).1, (hmaps_s hs).2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  refine ⟨hg.comp ((contDiff_const.mul (contDiff_id.pow r)).of_le le_top).contDiffOn hmaps,
    fun j hj1 hjr s hs ↦ ?_⟩
  rw [iteratedDeriv_comp_mul_pow hr ha0 ha1 hg j hj1 hjr s hs]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)).trans
    ((Finset.single_le_sum (f := term) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)).trans (le_max_right _ _))
  obtain ⟨hk1, hkj⟩ := Finset.mem_Icc.mp hk
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs.1 _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : r ≤ k * r := by simpa using Nat.mul_le_mul_right r hk1
  have h2 : (k - 1) * r + r = k * r := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
  calc |iteratedDeriv k g (a * s ^ r)| * s ^ (k * r - j)
      ≤ (C / (a * s ^ r) ^ (k - 1)) * s ^ (k * r - j) :=
        mul_le_mul_of_nonneg_right (hbd k hk1 (hkj.trans hjr) (a * s ^ r) (hmaps_s hs))
          (pow_nonneg hs.1.le _)
    _ = (C / a ^ (k - 1)) * s ^ (r - j) := by
        rw [mul_pow, ← pow_mul, mul_comm r (k - 1),
          show k * r - j = (k - 1) * r + (r - j) by omega, pow_add]
        field_simp [(pow_pos hs.1 _).ne', (pow_pos ha0 _).ne']
    _ ≤ C / a ^ (k - 1) := by
        simpa [mul_one] using
          mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1.le hs.2.le) (by positivity)

private lemma iteratedDeriv_comp_const_sub (k : ℕ) (g : ℝ → ℝ) (c t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ g (c - u)) t = (-1 : ℝ) ^ k * iteratedDeriv k g (c - t) := by
  rw [show (fun u : ℝ ↦ g (c - u)) =
    fun u ↦ (fun v ↦ g (v + c)) (-u) from funext fun u ↦ by ring_nf,
    iteratedDeriv_comp_neg k (fun v ↦ g (v + c)) t, smul_eq_mul,
    congrFun (iteratedDeriv_comp_add_const (n := k) (f := g) (s := c)) (-t)]; ring_nf

private lemma iteratedDeriv_comp_affine (k : ℕ) (g : ℝ → ℝ) (a c t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ g (a + c * u)) t = c ^ k * iteratedDeriv k g (a + c * t) := by
  rw [show (fun u : ℝ ↦ g (a + c * u)) = fun u ↦ (fun v ↦ g (v + a)) (c * u) from
      funext fun u ↦ by ring_nf,
    congrFun (TauCeti.iteratedDeriv_comp_mul_left k c (fun v ↦ g (v + a))) t, smul_eq_mul,
    congrFun (iteratedDeriv_comp_add_const (n := k) (f := g) (s := a)) (c * t)]; ring_nf

private noncomputable def threePieceMap (r : ℕ) : Fin 3 → ℝ → ℝ
  | 0 => fun s ↦ (2⁻¹ : ℝ) ^ r * s ^ r
  | 1 => fun s ↦ 1 - (2⁻¹ : ℝ) ^ r * s ^ r
  | 2 => fun s ↦ (2⁻¹ : ℝ) ^ r / 2 + (1 - (2⁻¹ : ℝ) ^ r) * s

private lemma mono_or_anti_reflect_mul {f : ℝ → ℝ} {c : ℝ}
    (hf : MonotoneOn f (Set.Ioo (0 : ℝ) 1) ∨ AntitoneOn f (Set.Ioo (0 : ℝ) 1)) :
    MonotoneOn (fun t ↦ c * f (1 - t)) (Set.Ioo (0 : ℝ) 1) ∨
      AntitoneOn (fun t ↦ c * f (1 - t)) (Set.Ioo (0 : ℝ) 1) := by
  have h1m : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → 1 - x ∈ Set.Ioo (0 : ℝ) 1 :=
    fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rcases hf with hm | ha <;> rcases le_total 0 c with hc | hc
  · exact Or.inr fun _ hx _ hy _ ↦ mul_le_mul_of_nonneg_left (hm (h1m hy) (h1m hx) (by linarith)) hc
  · exact Or.inl fun _ hx _ hy _ ↦ mul_le_mul_of_nonpos_left (hm (h1m hy) (h1m hx) (by linarith)) hc
  · exact Or.inl fun _ hx _ hy _ ↦ mul_le_mul_of_nonneg_left (ha (h1m hy) (h1m hx) (by linarith)) hc
  · exact Or.inr fun _ hx _ hy _ ↦ mul_le_mul_of_nonpos_left (ha (h1m hy) (h1m hx) (by linarith)) hc

private lemma exists_three_piece_bound {r : ℕ} (hr : 1 ≤ r) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ m : Fin 3, Set.MapsTo (threePieceMap r m) (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ m : Fin 3, ∃ s ∈ Set.Ioo (0 : ℝ) 1, threePieceMap r m s = t) ∧
      ∀ g : ℝ → ℝ,
        ContDiffOn ℝ (r : WithTop ℕ∞) g (Set.Ioo (0 : ℝ) 1) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv g t| ≤ 1) →
        (∀ k : ℕ, 1 ≤ k → k ≤ r →
          MonotoneOn (iteratedDeriv k g) (Set.Ioo (0 : ℝ) 1) ∨
            AntitoneOn (iteratedDeriv k g) (Set.Ioo (0 : ℝ) 1)) →
        ∀ m : Fin 3,
          ContDiffOn ℝ (r : WithTop ℕ∞) (fun s ↦ g (threePieceMap r m s)) (Set.Ioo (0 : ℝ) 1) ∧
            ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ s ∈ Set.Ioo (0 : ℝ) 1,
              |iteratedDeriv j (fun u ↦ g (threePieceMap r m u)) s| ≤ M := by
  let a : ℝ := (2⁻¹ : ℝ) ^ r
  have ha0 : 0 < a := pow_pos (by norm_num) r
  have ha_prev : a ≤ (2⁻¹ : ℝ) ^ (r - 1) := by
    have : (2⁻¹ : ℝ) ^ r = 2⁻¹ * (2⁻¹ : ℝ) ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
    have : 0 < (2⁻¹ : ℝ) ^ (r - 1) := pow_pos (by norm_num) _; dsimp only [a]; linarith
  have ha_half : a ≤ 1 / 2 := by
    simpa [a, one_div] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hr
  obtain ⟨M₁, hM₁_ge, hM₁⟩ :=
    iteratedDeriv_comp_pow_bounded hr ha0 ha_prev (one_le_mvtDerivBound r)
  let M₂ : ℝ := mvtDerivBound r / (a / 2) ^ (r - 1)
  refine ⟨max M₁ M₂, hM₁_ge.trans (le_max_left _ _), ?_, ?_, ?_⟩
  · intro m s hs; fin_cases m <;> dsimp only [threePieceMap]
    · have := pow_lt_one₀ hs.1.le hs.2 (by omega : r ≠ 0)
      exact ⟨mul_pos ha0 (pow_pos hs.1 r), by dsimp only [a] at ha0 ha_half; nlinarith⟩
    · have := pow_lt_one₀ hs.1.le hs.2 (by omega : r ≠ 0)
      have : 0 < (2⁻¹ : ℝ) ^ r * s ^ r := mul_pos ha0 (pow_pos hs.1 r)
      exact ⟨by dsimp only [a] at ha0 ha_half; nlinarith, by linarith⟩
    · exact ⟨by dsimp only [a] at ha0 ha_half; nlinarith [hs.1],
        by dsimp only [a] at ha0 ha_half; nlinarith [hs.2]⟩
  · have hrpow : ∀ u : ℝ, 0 < u → u < a →
        ∃ s ∈ Set.Ioo (0 : ℝ) 1, a * s ^ r = u := fun u hu hua ↦ by
      have hp : 0 < u / a := div_pos hu ha0
      refine ⟨(u / a) ^ ((r : ℝ)⁻¹), ⟨Real.rpow_pos_of_pos hp _,
        Real.rpow_lt_one hp.le ((div_lt_one ha0).mpr hua) (inv_pos.mpr (Nat.cast_pos.mpr hr))⟩, ?_⟩
      rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hp.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, mul_div_cancel₀ u ha0.ne']
    intro t ht; by_cases hlt : t < a
    · obtain ⟨s, hs, hse⟩ := hrpow t ht.1 hlt; exact ⟨0, s, hs, hse⟩
    · by_cases hgt : 1 - a < t
      · obtain ⟨s, hs, hse⟩ := hrpow (1 - t) (by linarith [ht.2]) (by linarith)
        exact ⟨1, s, hs, by dsimp only [threePieceMap, a] at hse ⊢; linarith⟩
      · have h1a : 0 < 1 - a := by linarith
        refine ⟨2, (t - a / 2) / (1 - a), ?_, ?_⟩
        · rw [Set.mem_Ioo, lt_div_iff₀ h1a, div_lt_iff₀ h1a]; exact ⟨by linarith, by linarith⟩
        · change a / 2 + (1 - a) * ((t - a / 2) / (1 - a)) = t
          rw [mul_div_cancel₀ _ h1a.ne']; ring
  · intro g hg hderiv hmono
    have hbd_of : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ (r : WithTop ℕ∞) f (Set.Ioo (0 : ℝ) 1) →
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv f t| ≤ 1) →
        (∀ k, 1 ≤ k → k ≤ r → MonotoneOn (iteratedDeriv k f) (Set.Ioo (0 : ℝ) 1) ∨
          AntitoneOn (iteratedDeriv k f) (Set.Ioo (0 : ℝ) 1)) →
        ∀ k, 1 ≤ k → k ≤ r → ∀ t ∈ Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ (r - 1)),
          |iteratedDeriv k f t| ≤ mvtDerivBound r / t ^ (k - 1) := fun hf hd hm k hk1 hkr t ht ↦
      (abs_iteratedDeriv_le_div_pow hf hd hm k hk1 hkr t
        ⟨ht.1, ht.2.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩).trans
        (div_le_div_of_nonneg_right (monotone_mvtDerivBound hkr) (pow_nonneg ht.1.le _))
    let gRev : ℝ → ℝ := fun t ↦ g (1 - t)
    have hgRev_cd : ContDiffOn ℝ (r : WithTop ℕ∞) gRev (Set.Ioo (0 : ℝ) 1) :=
      hg.comp ((contDiff_const.sub contDiff_id).of_le le_top).contDiffOn
        fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hgRev_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |deriv gRev t| ≤ 1 := fun t ht ↦ by
      have h1 := iteratedDeriv_comp_const_sub 1 g 1 t
      simp only [iteratedDeriv_one, pow_one, neg_one_mul] at h1
      rw [show deriv gRev t = -deriv g (1 - t) from h1, abs_neg]
      exact hderiv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hgRev_m : ∀ k, 1 ≤ k → k ≤ r → MonotoneOn (iteratedDeriv k gRev) (Set.Ioo (0 : ℝ) 1) ∨
        AntitoneOn (iteratedDeriv k gRev) (Set.Ioo (0 : ℝ) 1) := fun k hk1 hkr ↦ by
      rw [show iteratedDeriv k gRev = fun t ↦ (-1 : ℝ) ^ k * iteratedDeriv k g (1 - t) from
        funext fun t ↦ iteratedDeriv_comp_const_sub k g 1 t]
      exact mono_or_anti_reflect_mul (hmono k hk1 hkr)
    have hbd_g := hbd_of hg hderiv hmono; have hbd_gRev := hbd_of hgRev_cd hgRev_d hgRev_m
    intro m; fin_cases m
    · obtain ⟨hcd0, hb0⟩ := hM₁ g hg hbd_g
      exact ⟨hcd0, fun j hj1 hjr s hs ↦ (hb0 j hj1 hjr s hs).trans (le_max_left _ _)⟩
    · obtain ⟨hcd1, hb1⟩ := hM₁ gRev hgRev_cd hbd_gRev
      exact ⟨hcd1, fun j hj1 hjr s hs ↦ (hb1 j hj1 hjr s hs).trans (le_max_left _ _)⟩
    · have hmaps2 : Set.MapsTo (fun s : ℝ ↦ a / 2 + (1 - a) * s)
          (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) :=
        fun _ hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      refine ⟨hg.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).of_le
        le_top).contDiffOn hmaps2, fun j hj1 hjr s hs ↦ ?_⟩
      change |iteratedDeriv j (fun u : ℝ ↦ g (a / 2 + (1 - a) * u)) s| ≤ max M₁ M₂
      rw [iteratedDeriv_comp_affine, abs_mul, abs_of_pos (pow_pos (by linarith : 0 < 1 - a) j)]
      have ht1 : a / 2 ∈ Set.Ioo (0 : ℝ) ((2⁻¹ : ℝ) ^ (r - 1)) := ⟨by positivity, by linarith⟩
      have hpow : (a / 2) ^ (r - 1) ≤ (a / 2) ^ (j - 1) :=
        pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      have hC0 : 0 ≤ mvtDerivBound r := by linarith [one_le_mvtDerivBound r]
      have hbd1 : |iteratedDeriv j g (a / 2)| ≤ M₂ := (hbd_g j hj1 hjr (a / 2) ht1).trans
        (div_le_div_of_nonneg_left hC0 (pow_pos (by positivity) _) hpow)
      have hbd2 : |iteratedDeriv j g (1 - a / 2)| ≤ M₂ := by
        have hEq : |iteratedDeriv j g (1 - a / 2)| = |iteratedDeriv j gRev (a / 2)| := by
          rw [show iteratedDeriv j gRev (a / 2) = (-1 : ℝ) ^ j * iteratedDeriv j g (1 - a / 2)
            from iteratedDeriv_comp_const_sub j g 1 (a / 2), abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul]
        exact hEq.symm ▸ (hbd_gRev j hj1 hjr (a / 2) ht1).trans
          (div_le_div_of_nonneg_left hC0 (pow_pos (by positivity) _) hpow)
      have hmid := (abs_le_max_of_monotone_or_antitone (hmono j hj1 hjr)
        ⟨by positivity, by linarith⟩ (hmaps2 hs) ⟨by linarith, by linarith⟩
        (by nlinarith [hs.1]) (by nlinarith [hs.2])).trans (max_le hbd1 hbd2)
      exact ((mul_le_mul (pow_le_one₀ (by linarith) (by linarith)) hmid (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M₂)).trans (le_max_right M₁ M₂)

private lemma norm_iteratedFDeriv_fin1_eq_abs_iteratedDeriv (j : ℕ) (h : ℝ → ℝ)
    (x : Fin 1 → ℝ) :
    ‖iteratedFDeriv ℝ j (fun u : Fin 1 → ℝ ↦ h (u 0)) x‖ = |iteratedDeriv j h (x 0)| := by
  let e : (Fin 1 → ℝ) ≃ₗᵢ[ℝ] ℝ :=
    { LinearEquiv.funUnique (Fin 1) ℝ ℝ with norm_map' := fun u ↦ by simp [Pi.norm_def] }
  rw [show (fun u : Fin 1 → ℝ ↦ h (u 0)) = h ∘ e from rfl, e.norm_iteratedFDeriv_comp_right,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; rfl

/-! ### Section 4: Uniform 1D $C^r$ Reparameterization of a Definable Family of Functions -/

namespace OMinimalStructure

private lemma isDefinableFun_pow {D : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun U f) :
    ∀ k : ℕ, D.IsDefinableFun U (fun x ↦ f x ^ k)
  | 0 => (IsDefinableFun.const hf.definable_domain 1).congr fun _ _ ↦ by simp
  | k + 1 => ((isDefinableFun_pow hf k).mul hf).congr fun _ _ ↦ by rw [pow_succ]

private lemma append_fin1_eq_snoc {p : ℕ} (w : Fin p → ℝ) (u : Fin 1 → ℝ) :
    Fin.append w u = Fin.snoc w (u 0) := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hidx : Fin.last p = Fin.natAdd p (0 : Fin 1) := by ext; simp
    rw [hidx, Fin.append_right, ← hidx, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]; exact Fin.append_left w u j

private lemma biUnion_cellPartition_filter_eq {D : OMinimalStructure} {k n : ℕ}
    {𝒟 : Finset (Set (Fin n → ℝ))} (h𝒟 : D.IsSmoothCellPartition k 𝒟)
    {U : Set (Fin n → ℝ)} [DecidablePred (· ⊆ U)]
    (hcompat : ∀ C ∈ 𝒟, C ⊆ U ∨ Disjoint C U) :
    (⋃ C ∈ 𝒟.filter (· ⊆ U), C) = U := by
  ext z; simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨_, hCU⟩, hzC⟩ ↦ hCU hzC, fun hzU ↦ ?_⟩
  obtain ⟨C, hC𝒟, hzC⟩ := Set.mem_iUnion₂.mp (h𝒟.2.2 ▸ Set.mem_univ z)
  exact (hcompat C hC𝒟).elim (fun hCU ↦ ⟨C, ⟨hC𝒟, hCU⟩, hzC⟩)
    (fun hd ↦ False.elim (Set.disjoint_left.mp hd hzC hzU))

private abbrev bandSet {p : ℕ} (B : Set (Fin p → ℝ)) (a b : (Fin p → ℝ) → ℝ) :
    Set (Fin (p + 1) → ℝ) :=
  {z | Fin.init z ∈ B ∧ a (Fin.init z) < z (Fin.last p) ∧ z (Fin.last p) < b (Fin.init z)}

private abbrev fiberImg {p k : ℕ} (U : Set (Fin (p + 1) → ℝ))
    (F : (Fin (p + 1) → ℝ) → (Fin k → ℝ)) : Set (Fin (p + k) → ℝ) :=
  {z | ∃ t : ℝ, Fin.snoc (splitLeft z) t ∈ U ∧ splitRight z = F (Fin.snoc (splitLeft z) t)}

private lemma biUnion_cellPartition_image_eq {D : OMinimalStructure} {k p m : ℕ}
    {𝒟 : Finset (Set (Fin (p + 1) → ℝ))} (h𝒟 : D.IsSmoothCellPartition k 𝒟)
    {U : Set (Fin (p + 1) → ℝ)} [DecidablePred (· ⊆ U)]
    (hcompat : ∀ C ∈ 𝒟, C ⊆ U ∨ Disjoint C U)
    (F : (Fin (p + 1) → ℝ) → (Fin m → ℝ)) :
    (⋃ C ∈ 𝒟.filter (· ⊆ U), fiberImg C F) = fiberImg U F := by
  have hU := biUnion_cellPartition_filter_eq h𝒟 hcompat
  ext z; simp only [Set.mem_iUnion, exists_prop, mem_ofPred_eq]
  exact ⟨fun ⟨C, hC, t, htC, heq⟩ ↦ ⟨t, hU ▸ Set.mem_biUnion hC htC, heq⟩,
    fun ⟨t, htU, heq⟩ ↦
      let ⟨C, hC, htC⟩ := Set.mem_iUnion₂.mp (hU.symm ▸ htU); ⟨C, hC, t, htC, heq⟩⟩

private lemma isOpen_band_fiber {p : ℕ} {B : Set (Fin p → ℝ)} {a b : (Fin p → ℝ) → ℝ}
    {C : Set (Fin (p + 1) → ℝ)} (hC : C = bandSet B a b) (w : Fin p → ℝ) :
    IsOpen {t : ℝ | Fin.snoc w t ∈ C} := by
  rw [hC]; by_cases hw : w ∈ B
  · convert isOpen_Ioo (a := a w) (b := b w) using 1; ext t; simp [hw]
  · convert isOpen_empty using 1; ext t; simp [hw]

private lemma isSmoothCell_last_bounded_cases {D : OMinimalStructure} {k p : ℕ}
    {τ : CellType (p + 1)} {C : Set (Fin (p + 1) → ℝ)} (hC : D.IsSmoothCell k τ C)
    (hC_Ioo : ∀ z ∈ C, z (Fin.last p) ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ (B : Set (Fin p → ℝ)) (c : (Fin p → ℝ) → ℝ),
        D.IsDefinable B ∧ D.IsDefinableFun B c ∧
          C = {z : Fin (p + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last p) = c (Fin.init z)}) ∨
    (∃ (B : Set (Fin p → ℝ)) (a b : (Fin p → ℝ) → ℝ),
        D.IsDefinable B ∧ D.IsDefinableFun B a ∧ D.IsDefinableFun B b ∧
          (∀ w ∈ B, 0 ≤ a w ∧ a w < b w ∧ b w ≤ 1) ∧ C = bandSet B a b) := by
  cases hC with
  | @graph _ _ B c hB hc => exact Or.inl ⟨B, c, hB.isDefinable, hc.1, rfl⟩
  | @bandOpen _ _ B hB =>
    obtain ⟨w, hw⟩ := hB.nonempty
    have := (hC_Ioo (Fin.snoc w 2) (by simpa using hw)).2; norm_num at this
  | @bandLower _ _ B a hB _ =>
    obtain ⟨w, hw⟩ := hB.nonempty
    have hlt := (hC_Ioo (Fin.snoc w (max (a w) 1 + 1))
      ⟨by simpa using hw, by simp; linarith [le_max_left (a w) 1]⟩).2
    simp only [Fin.snoc_last] at hlt; linarith [le_max_right (a w) 1]
  | @bandUpper _ _ B b hB _ =>
    obtain ⟨w, hw⟩ := hB.nonempty
    have hpos := (hC_Ioo (Fin.snoc w (min (b w) 0 - 1))
      ⟨by simpa using hw, by simp; linarith [min_le_left (b w) 0]⟩).1
    simp only [Fin.snoc_last] at hpos; linarith [min_le_right (b w) 0]
  | @bandBounded _ _ B a b hB ha hb hab =>
    refine Or.inr ⟨B, a, b, hB.isDefinable, ha.1, hb.1, fun w hw ↦ ⟨?_, hab w hw, ?_⟩, rfl⟩
    · by_contra hneg; push Not at hneg
      have hpos := (hC_Ioo (Fin.snoc w ((a w + min 0 (b w)) / 2)) ⟨by simpa using hw,
        by simp; linarith [lt_min hneg (hab w hw)],
        by simp; linarith [lt_min hneg (hab w hw), min_le_right 0 (b w)]⟩).1
      simp only [Fin.snoc_last] at hpos; linarith [lt_min hneg (hab w hw), min_le_left 0 (b w)]
    · by_contra hgt; push Not at hgt
      have hlt := (hC_Ioo (Fin.snoc w ((max 1 (a w) + b w) / 2)) ⟨by simpa using hw,
        by simp; linarith [max_lt hgt (hab w hw), le_max_right 1 (a w)],
        by simp; linarith [max_lt hgt (hab w hw)]⟩).2
      simp only [Fin.snoc_last] at hlt; linarith [max_lt hgt (hab w hw), le_max_left 1 (a w)]

private lemma hasUniformReparam_graphCell_image {D : OMinimalStructure} {r m p k : ℕ}
    {B : Set (Fin p → ℝ)} {c : (Fin p → ℝ) → ℝ} {C : Set (Fin (p + 1) → ℝ)}
    {F : (Fin (p + 1) → ℝ) → (Fin k → ℝ)} (hB : D.IsDefinable B) (hc : D.IsDefinableFun B c)
    (hC_eq : C = {z : Fin (p + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last p) = c (Fin.init z)})
    (hF : D.IsDefinableMap C F) (hF_cube : ∀ z ∈ C, F z ∈ posUnitCube k) :
    HasUniformReparameterization D r m (fiberImg C F) := by
  let Φ : (Fin (p + m) → ℝ) → (Fin k → ℝ) := fun z ↦ F (Fin.snoc (splitLeft z) (c (splitLeft z)))
  refine hasUniformReparameterization_iff.mpr
    ⟨1, fun _ ↦ B, fun _ ↦ Φ, fun _ ↦ hB, fun _ ↦ ?_, fun _ w hw ↦ ?_, fun w y hy ↦ ?_⟩
  · have hdom : D.IsDefinable {z : Fin (p + m) → ℝ |
        (fun a ↦ z (Fin.castAdd m a)) ∈ B ∧ (fun b ↦ z (Fin.natAdd p b)) ∈ posUnitCube m} :=
      hB.preimage_splitLeft.inter (isDefinable_posUnitCube D m).preimage_splitRight
    have hc_dom := hc.comp_map ⟨hdom, fun a ↦ IsDefinableFun.proj hdom (Fin.castAdd m a)⟩
      fun _ hz ↦ hz.1
    exact hF.comp ⟨hdom, fun i ↦ Fin.lastCases (hc_dom.congr fun _ _ ↦ by
        simp only [Fin.snoc_last, Function.comp_apply]
        exact congrArg c (funext fun a ↦ (splitLeft_apply _ a).symm))
      (fun a ↦ (IsDefinableFun.proj hdom (Fin.castAdd m a)).congr fun _ _ ↦ by
        simp [splitLeft_apply]) i⟩ fun z hz ↦ by
      rw [hC_eq]; exact ⟨by simp only [Fin.init_snoc]; exact hz.1, by simp⟩
  · have hwC : Fin.snoc w (c w) ∈ C := by rw [hC_eq]; exact ⟨by simpa using hw, by simp⟩
    rw [show (fun t : Fin m → ℝ ↦ Φ (Fin.append w t)) = fun _ ↦ F (Fin.snoc w (c w)) from
      funext fun _ ↦ by simp [Φ, splitLeft_append]]
    exact ⟨IsSmoothBoundedParam.const zero_le_one fun i ↦
      (abs_lt_one_of_mem_posUnitCube (hF_cube _ hwC) i).le, fun _ _ ↦
      ⟨c w, by simpa [splitLeft_append] using hwC, by simp [splitLeft_append, splitRight_append]⟩⟩
  · obtain ⟨t, htC, hyt⟩ := hy; simp only [splitLeft_append, splitRight_append] at htC hyt
    rw [hC_eq] at htC; obtain ⟨u₀, hu₀⟩ := nonempty_posUnitCube m
    exact Set.mem_iUnion₂.mpr ⟨0, by simpa using htC.1, u₀, hu₀,
      by have : t = c w := by simpa using htC.2
         simp [Φ, splitLeft_append, ← this, hyt]⟩

private noncomputable def iterLastDeriv {p : ℕ} :
    ℕ → ((Fin (p + 1) → ℝ) → ℝ) → ((Fin (p + 1) → ℝ) → ℝ)
  | 0, f => f
  | d + 1, f => partialDeriv (Fin.last p) (iterLastDeriv d f)

private lemma iterLastDeriv_definable_and_eq {D : OMinimalStructure} {p R : ℕ}
    {V : Set (Fin (p + 1) → ℝ)} {f : (Fin (p + 1) → ℝ) → ℝ}
    (hV_open : ∀ w : Fin p → ℝ, IsOpen {t : ℝ | Fin.snoc w t ∈ V})
    (hf : D.IsDefinableFun V f)
    (hf_cd : ∀ w : Fin p → ℝ,
      ContDiffOn ℝ (R : WithTop ℕ∞) (fun t : ℝ ↦ f (Fin.snoc w t)) {t : ℝ | Fin.snoc w t ∈ V}) :
    ∀ d ≤ R,
      D.IsDefinableFun V (iterLastDeriv d f) ∧
        ∀ (w : Fin p → ℝ) (t : ℝ), Fin.snoc w t ∈ V →
          iterLastDeriv d f (Fin.snoc w t) = iteratedDeriv d (fun s ↦ f (Fin.snoc w s)) t := by
  intro d hd
  induction d with
  | zero => exact ⟨hf, fun _ _ _ ↦ by simp [iterLastDeriv]⟩
  | succ d ih =>
    obtain ⟨hdef_d, heq_d⟩ := ih (Nat.le_of_succ_le hd)
    have hidx : Fin.natAdd p (0 : Fin 1) = Fin.last p := by ext; simp
    have hVo_fin1 : ∀ w : Fin p → ℝ, IsOpen {u : Fin 1 → ℝ | Fin.append w u ∈ V} := fun w ↦ by
      rw [show {u : Fin 1 → ℝ | Fin.append w u ∈ V} =
          (fun u : Fin 1 → ℝ ↦ u 0) ⁻¹' {t : ℝ | Fin.snoc w t ∈ V} from by
        ext u; simp [append_fin1_eq_snoc]]
      exact (hV_open w).preimage (continuous_apply 0)
    have hupd : ∀ (z : Fin (p + 1) → ℝ) (s : ℝ),
        Function.update z (Fin.natAdd p 0) s = Fin.snoc (Fin.init z) s := fun z s ↦ by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [← hidx, Function.update_self, hidx, Fin.snoc_last]
      · rw [hidx, Function.update_of_ne (Fin.castSucc_lt_last j).ne, Fin.snoc_castSucc]; rfl
    have hev : ∀ (w : Fin p → ℝ) (t : ℝ), Fin.snoc w t ∈ V →
        (fun s : ℝ ↦ iterLastDeriv d f (Fin.snoc w s)) =ᶠ[𝓝 t]
          iteratedDeriv d (fun s ↦ f (Fin.snoc w s)) := fun w t ht ↦ by
      filter_upwards [(hV_open w).mem_nhds ht] with s hs; exact heq_d w s hs
    have hdiff : ∀ z ∈ V, DifferentiableAt ℝ
        (fun s : ℝ ↦ iterLastDeriv d f (Function.update z (Fin.natAdd p 0) s))
        (z (Fin.natAdd p 0)) := fun z hz ↦ by
      have hzs : Fin.snoc (Fin.init z) (z (Fin.last p)) ∈ V := by rwa [Fin.snoc_init_self]
      refine ((hasDerivAt_iteratedDeriv_of_isOpen (hV_open (Fin.init z)) (hf_cd (Fin.init z))
        (by omega : d < R) hzs).differentiableAt).congr_of_eventuallyEq ?_
      simpa only [hupd] using hev (Fin.init z) (z (Fin.last p)) hzs
    refine ⟨by simpa only [iterLastDeriv, hidx] using
      IsDefinableFun.partialDeriv_right hVo_fin1 hdef_d (0 : Fin 1) hdiff, fun w t ht ↦ ?_⟩
    have hEq_fun : (fun s : ℝ ↦ iterLastDeriv d f (Function.update (Fin.snoc w t) (Fin.last p) s)) =
        fun s : ℝ ↦ iterLastDeriv d f (Fin.snoc w s) := funext fun s ↦ by
      rw [← hidx, hupd (Fin.snoc w t) s, Fin.init_snoc]
    simp only [iterLastDeriv, partialDeriv, Fin.snoc_last, hEq_fun]
    rw [(hev w t ht).deriv_eq, ← iteratedDeriv_succ]

private lemma exists_uniform_reparam_lip1 {D : OMinimalStructure} {r p k : ℕ} (hr : 1 ≤ r)
    {V : Set (Fin (p + 1) → ℝ)} {F : (Fin (p + 1) → ℝ) → (Fin k → ℝ)}
    (hF : D.IsDefinableMap V F) (hV_Ioo : ∀ z ∈ V, z (Fin.last p) ∈ Set.Ioo (0 : ℝ) 1)
    (hV_open : ∀ w : Fin p → ℝ, IsOpen {t : ℝ | Fin.snoc w t ∈ V})
    (hF_cube : ∀ z ∈ V, F z ∈ posUnitCube k)
    (hF_cd : ∀ (w : Fin p → ℝ) (i : Fin k), ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun t : ℝ ↦ F (Fin.snoc w t) i) {t : ℝ | Fin.snoc w t ∈ V})
    (hF_lip : ∀ (w : Fin p → ℝ) (t : ℝ), Fin.snoc w t ∈ V → ∀ i : Fin k,
      |deriv (fun s : ℝ ↦ F (Fin.snoc w s) i) t| ≤ 1) :
    HasUniformReparameterization D r 1 (fiberImg V F) := by
  classical
  have hiter := fun (d : Fin (r + 2)) (i : Fin k) ↦
    iterLastDeriv_definable_and_eq hV_open (hF.2 i) (fun w ↦ hF_cd w i) d.1 (by omega)
  let signSet : Fin (r + 2) × Fin k → Set (Fin (p + 1) → ℝ) := fun q ↦
    {z | z ∈ V ∧ 0 ≤ iterLastDeriv q.1.1 (fun u ↦ F u q.2) z}
  obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_smooth_nat (D := D) 0
    (insert V (Finset.univ.image signSet)) fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact hF.1
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hA'
        exact IsDefinable.le_fun (IsDefinableFun.const hF.1 0) (hiter q.1 q.2).1
  rw [← biUnion_cellPartition_image_eq h𝒟
    (fun C hC ↦ hcompat C hC V (Finset.mem_insert_self _ _)) F]
  refine HasUniformReparameterization.biUnion_finset (𝒟.filter (· ⊆ V)) fun C hC ↦ ?_
  obtain ⟨hC𝒟, hCV⟩ := Finset.mem_filter.mp hC
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
  have hFC_def : D.IsDefinableMap C F :=
    ⟨hCcell.isDefinable, fun i ↦ (hF.2 i).restrict hCcell.isDefinable hCV⟩
  rcases isSmoothCell_last_bounded_cases hCcell (fun z hz ↦ hV_Ioo z (hCV hz)) with
      ⟨B, c, hB, hc, rfl⟩ | ⟨B, a, b, hB, ha, hb, hab, rfl⟩
  · exact hasUniformReparam_graphCell_image hB hc rfl hFC_def fun z hz ↦ hF_cube z (hCV hz)
  · obtain ⟨M, hM1, hψ_maps, hψ_cov, hψ_bd⟩ := exists_three_piece_bound hr
    let Φ : Fin 3 → (Fin (p + 1) → ℝ) → (Fin k → ℝ) := fun m z ↦
      F (Fin.snoc (splitLeft z) (a (splitLeft z) +
        (b (splitLeft z) - a (splitLeft z)) * threePieceMap r m (splitRight z 0)))
    have hX_bd : ∀ w y, Fin.append w y ∈ fiberImg (bandSet B a b) F → ∀ i, |y i| ≤ 1 := by
      rintro w y ⟨t, htC, hyt⟩ i; simp only [splitLeft_append, splitRight_append] at htC hyt
      rw [hyt]; exact (abs_lt_one_of_mem_posUnitCube (hF_cube _ (hCV htC)) i).le
    refine hasUniformReparameterization_of_bounded (M := M) hX_bd 3 (fun _ ↦ B) Φ (fun _ ↦ hB)
      (fun m ↦ ?_) (fun m w hw ↦ ?_) (fun w y hy ↦ ?_)
    · let dom : Set (Fin (p + 1) → ℝ) :=
        {z | (fun i ↦ z (Fin.castAdd 1 i)) ∈ B ∧ (fun j ↦ z (Fin.natAdd p j)) ∈ posUnitCube 1}
      have hdom : D.IsDefinable dom :=
        hB.preimage_splitLeft.inter (isDefinable_posUnitCube D 1).preimage_splitRight
      have hld : D.IsDefinableMap dom (splitLeft (p := p) (n := 1)) :=
        ⟨hdom, fun i ↦ IsDefinableFun.proj hdom (Fin.castAdd 1 i)⟩
      have hs0 := IsDefinableFun.proj hdom (Fin.natAdd p (0 : Fin 1))
      have hψ_d : D.IsDefinableFun dom (fun z ↦ threePieceMap r m (splitRight z 0)) := by
        fin_cases m <;> dsimp only [threePieceMap]
        · exact (IsDefinableFun.const hdom ((2⁻¹ : ℝ) ^ r)).mul (isDefinableFun_pow hs0 r)
        · exact (IsDefinableFun.const hdom 1).sub
            ((IsDefinableFun.const hdom ((2⁻¹ : ℝ) ^ r)).mul (isDefinableFun_pow hs0 r))
        · exact (IsDefinableFun.const hdom ((2⁻¹ : ℝ) ^ r / 2)).add
            ((IsDefinableFun.const hdom (1 - (2⁻¹ : ℝ) ^ r)).mul hs0)
      have ha_d := ha.comp_map hld fun _ hz ↦ hz.1
      have ht_d := ha_d.add (((hb.comp_map hld fun _ hz ↦ hz.1).sub ha_d).mul hψ_d)
      refine hF.comp ⟨hdom, fun i ↦ Fin.lastCases (ht_d.congr fun _ _ ↦ by simp)
        (fun j ↦ (IsDefinableFun.proj hdom (Fin.castAdd 1 j)).congr fun _ _ ↦ by
          simp [splitLeft_apply]) i⟩ fun z hz ↦ hCV ?_
      have hu : threePieceMap r m (splitRight z 0) ∈ Set.Ioo (0 : ℝ) 1 :=
        hψ_maps m ((mem_posUnitCube_iff.mp hz.2) 0)
      have hz1 : splitLeft (p := p) (n := 1) z ∈ B := hz.1
      have hba : 0 < b (splitLeft z) - a (splitLeft z) := by linarith [(hab _ hz1).2.1]
      exact ⟨by simp only [Fin.init_snoc]; exact hz1, by simp; nlinarith [hu.1],
        by simp; nlinarith [hu.2]⟩
    · have hba_pos : 0 < b w - a w := by linarith [(hab w hw).2.1]
      have hba_le1 : b w - a w ≤ 1 := by linarith [(hab w hw).1, (hab w hw).2.2]
      have hmemC : ∀ t ∈ Set.Ioo (a w) (b w), Fin.snoc w t ∈ bandSet B a b :=
        fun t ht ↦ ⟨by simpa using hw, by simpa using ht.1, by simpa using ht.2⟩
      have hIoo_sub : Set.Ioo (a w) (b w) ⊆ {t | Fin.snoc w t ∈ V} := fun t ht ↦ hCV (hmemC t ht)
      have hL_maps : Set.MapsTo (fun u : ℝ ↦ a w + (b w - a w) * u)
          (Set.Ioo (0 : ℝ) 1) (Set.Ioo (a w) (b w)) :=
        fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      have hcoord := fun i : Fin k ↦ by
        let g : ℝ → ℝ := fun u ↦ F (Fin.snoc w (a w + (b w - a w) * u)) i
        have hg_cd : ContDiffOn ℝ (r : WithTop ℕ∞) g (Set.Ioo (0 : ℝ) 1) :=
          ((hF_cd w i).of_le (by exact_mod_cast Nat.le_succ r)).comp
            ((contDiff_const.add (contDiff_const.mul contDiff_id)).of_le le_top).contDiffOn
            (fun u hu ↦ hIoo_sub (hL_maps hu))
        have hg_d : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |deriv g u| ≤ 1 := fun u hu ↦ by
          have h1 := iteratedDeriv_comp_affine 1 (fun t ↦ F (Fin.snoc w t) i) (a w) (b w - a w) u
          simp only [iteratedDeriv_one, pow_one] at h1
          rw [show deriv g u = (b w - a w) * deriv (fun t ↦ F (Fin.snoc w t) i)
            (a w + (b w - a w) * u) from h1, abs_mul, abs_of_pos hba_pos]
          nlinarith [hF_lip w (a w + (b w - a w) * u) (hIoo_sub (hL_maps hu)) i]
        refine hψ_bd g hg_cd hg_d (fun d hd1 hdr ↦ ?_) m
        let q : Fin (r + 2) × Fin k := (⟨d + 1, by omega⟩, i)
        have hFd_cd : ContDiffOn ℝ (1 : WithTop ℕ∞)
            (iteratedDeriv d (fun t ↦ F (Fin.snoc w t) i)) (Set.Ioo (a w) (b w)) := by
          simpa only [Nat.cast_one] using contDiffOn_iteratedDeriv_of_isOpen isOpen_Ioo d 1
            (((hF_cd w i).mono hIoo_sub).of_le (by exact_mod_cast (by omega : d + 1 ≤ r + 1)))
        have hFd_diff : DifferentiableOn ℝ (iteratedDeriv d (fun t ↦ F (Fin.snoc w t) i))
            (interior (Set.Ioo (a w) (b w))) := fun t ht ↦
          ((hFd_cd.contDiffAt (isOpen_Ioo.mem_nhds (by simpa [interior_Ioo] using ht)))
            |>.differentiableAt one_ne_zero).differentiableWithinAt
        have hfl := fun u ↦
          iteratedDeriv_comp_affine d (fun t ↦ F (Fin.snoc w t) i) (a w) (b w - a w) u
        rcases hcompat _ hC𝒟 (signSet q) (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem signSet (Finset.mem_univ q))) with hsub | hdisj
        · have hm := monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hFd_cd.continuousOn hFd_diff
            fun t ht ↦ by rw [interior_Ioo] at ht; have hnn := (hsub (hmemC t ht)).2
                          rwa [(hiter q.1 q.2).2 w t (hCV (hmemC t ht)), iteratedDeriv_succ] at hnn
          exact Or.inl fun x hx y hy _ ↦ by
            rw [hfl x, hfl y]; exact mul_le_mul_of_nonneg_left
              (hm (hL_maps hx) (hL_maps hy) (by nlinarith)) (pow_nonneg hba_pos.le d)
        · have ha_f := antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hFd_cd.continuousOn hFd_diff
            fun t ht ↦ by
              rw [interior_Ioo] at ht
              have hneg : ¬ 0 ≤ iterLastDeriv (d + 1) (fun u ↦ F u i) (Fin.snoc w t) :=
                fun h0 ↦ Set.disjoint_left.mp hdisj (hmemC t ht) ⟨hCV (hmemC t ht), h0⟩
              rw [(hiter q.1 q.2).2 w t (hCV (hmemC t ht)), iteratedDeriv_succ] at hneg; linarith
          exact Or.inr fun x hx y hy _ ↦ by
            rw [hfl x, hfl y]; exact mul_le_mul_of_nonneg_left
              (ha_f (hL_maps hx) (hL_maps hy) (by nlinarith)) (pow_nonneg hba_pos.le d)
      refine ⟨isSmoothBoundedParam_iff.mpr ⟨contDiffOn_pi.mpr fun i ↦ ?_, fun j hj s hs i ↦ ?_⟩,
        fun s hs ↦ ⟨a w + (b w - a w) * threePieceMap r m (s 0),
          by simp only [splitLeft_append]
             exact hmemC _ (hL_maps (hψ_maps m ((mem_posUnitCube_iff.mp hs) 0))),
          by simp [Φ, splitLeft_append, splitRight_append]⟩⟩
      · rw [show (fun s : Fin 1 → ℝ ↦ Φ m (Fin.append w s) i) =
            (fun u : ℝ ↦ F (Fin.snoc w (a w + (b w - a w) * threePieceMap r m u)) i) ∘
              (fun s : Fin 1 → ℝ ↦ s 0) from
          funext fun s ↦ by simp [Φ, splitLeft_append, splitRight_append]]
        exact (hcoord i).1.comp ((contDiff_coord (n := 1) 0).of_le le_top).contDiffOn
          fun _ hs ↦ (mem_posUnitCube_iff.mp hs) 0
      · rw [show (fun u : Fin 1 → ℝ ↦ Φ m (Fin.append w u) i) = fun u : Fin 1 → ℝ ↦
              F (Fin.snoc w (a w + (b w - a w) * threePieceMap r m (u 0))) i from
            funext fun u ↦ by simp [Φ, splitLeft_append, splitRight_append],
          norm_iteratedFDeriv_fin1_eq_abs_iteratedDeriv j
            (fun u ↦ F (Fin.snoc w (a w + (b w - a w) * threePieceMap r m u)) i) s]
        cases j with
        | zero =>
          rw [iteratedDeriv_zero]
          exact (abs_lt_one_of_mem_posUnitCube (hF_cube _ (hIoo_sub (hL_maps
            (hψ_maps m ((mem_posUnitCube_iff.mp hs) 0))))) i).le.trans hM1
        | succ j' =>
          exact (hcoord i).2 (j' + 1) (Nat.succ_pos _) hj (s 0) ((mem_posUnitCube_iff.mp hs) 0)
    · obtain ⟨t, htC, hyt⟩ := hy; simp only [splitLeft_append, splitRight_append] at htC hyt
      have hwB : w ∈ B := by simpa using htC.1
      have hba_pos : 0 < b w - a w := by linarith [(hab w hwB).2.1]
      have hu_mem : (t - a w) / (b w - a w) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ hba_pos, div_lt_iff₀ hba_pos]
        exact ⟨by linarith [show a w < t by simpa using htC.2.1],
          by linarith [show t < b w by simpa using htC.2.2]⟩
      obtain ⟨m, s, hs, hsm⟩ := hψ_cov _ hu_mem
      refine Set.mem_iUnion₂.mpr ⟨m, hwB, fun _ ↦ s, mem_posUnitCube_iff.mpr fun _ ↦ hs, ?_⟩
      simp only [Φ, splitLeft_append, splitRight_append, hsm]
      rw [mul_div_cancel₀ _ hba_pos.ne', add_sub_cancel, ← hyt]

private lemma exists_uniform_reparam_swap {D : OMinimalStructure} {r p k : ℕ} (hr : 1 ≤ r)
    {B : Set (Fin p → ℝ)} {a b : (Fin p → ℝ) → ℝ} {F : (Fin (p + 1) → ℝ) → (Fin k → ℝ)}
    (hF : D.IsDefinableMap (bandSet B a b) F) (hF_cube : ∀ z ∈ bandSet B a b, F z ∈ posUnitCube k)
    (hF_cd : ∀ w ∈ B, ∀ i : Fin k, ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞)
      (fun t : ℝ ↦ F (Fin.snoc w t) i) (Set.Ioo (a w) (b w))) (i₀ : Fin k)
    (hsign : (∀ w ∈ B, ∀ t ∈ Set.Ioo (a w) (b w), 1 ≤ deriv (fun s ↦ F (Fin.snoc w s) i₀) t) ∨
      (∀ w ∈ B, ∀ t ∈ Set.Ioo (a w) (b w), deriv (fun s ↦ F (Fin.snoc w s) i₀) t ≤ -1))
    (hdom : ∀ w ∈ B, ∀ t ∈ Set.Ioo (a w) (b w), ∀ i : Fin k,
      |deriv (fun s ↦ F (Fin.snoc w s) i) t| ≤ |deriv (fun s ↦ F (Fin.snoc w s) i₀) t|) :
    HasUniformReparameterization D r 1 (fiberImg (bandSet B a b) F) := by
  let C := bandSet B a b
  let projC : (Fin ((p + 1) + 1) → ℝ) → (Fin (p + 1) → ℝ) :=
    fun u ↦ Fin.snoc (Fin.init (Fin.init u)) (u (Fin.last (p + 1)))
  let R : Set (Fin ((p + 1) + 1) → ℝ) :=
    {u | projC u ∈ C ∧ F (projC u) i₀ = u (Fin.last p).castSucc}
  have hR_def : D.IsDefinable R := by
    have hC' : D.IsDefinable {u : Fin ((p + 1) + 1) → ℝ | projC u ∈ C} := by
      refine (hF.1.preimage_coord (Fin.lastCases (Fin.last (p + 1))
        fun j ↦ j.castSucc.castSucc)).of_eq (Set.ext fun u ↦ iff_of_eq <| congrArg (· ∈ C) ?_)
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [projC, Fin.init]
    exact IsDefinable.eq_fun ((hF.2 i₀).comp_map ⟨hC', fun i ↦ Fin.lastCases
      ((IsDefinableFun.proj hC' (Fin.last (p + 1))).congr fun _ _ ↦ by simp [projC])
      (fun j ↦ (IsDefinableFun.proj hC' j.castSucc.castSucc).congr fun _ _ ↦ by
        simp [projC, Fin.init]) i⟩ fun _ hu ↦ hu) (IsDefinableFun.proj hC' (Fin.last p).castSucc)
  let V : Set (Fin (p + 1) → ℝ) := {z | ∃ t : ℝ, Fin.snoc z t ∈ R}
  have hV_def : D.IsDefinable V := hR_def.exists_snoc
  obtain ⟨h, hh_univ, hh_mem⟩ := exists_definableFun_skolem hR_def
  have hh_def : D.IsDefinableFun V h := hh_univ.restrict hV_def (Set.subset_univ V)
  have hh_prop : ∀ z ∈ V,
      Fin.snoc (Fin.init z) (h z) ∈ C ∧ F (Fin.snoc (Fin.init z) (h z)) i₀ = z (Fin.last p) :=
    fun z hz ↦ by
      simpa [R, projC, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] using hh_mem z hz
  have hinj : ∀ w ∈ B, Set.InjOn (fun t : ℝ ↦ F (Fin.snoc w t) i₀) (Set.Ioo (a w) (b w)) := by
    intro w hw
    have hcd1 := (hF_cd w hw i₀).of_le (by exact_mod_cast Nat.succ_pos r : (1 : WithTop ℕ∞) ≤ _)
    rcases hsign with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcd1.continuousOn fun t ht ↦ by
        rw [interior_Ioo] at ht; linarith [hpos w hw t ht]).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcd1.continuousOn fun t ht ↦ by
        rw [interior_Ioo] at ht; linarith [hneg w hw t ht]).injOn
  have hdu_ge1 : ∀ w ∈ B, ∀ t ∈ Set.Ioo (a w) (b w),
      1 ≤ |deriv (fun s ↦ F (Fin.snoc w s) i₀) t| := fun w hw t ht ↦
    hsign.elim (fun hp ↦ (hp w hw t ht).trans (le_abs_self _))
      (fun hn ↦ by have := hn w hw t ht; rw [abs_of_neg (by linarith)]; linarith)
  have hinv_loc : ∀ (w : Fin p → ℝ) (y : ℝ), Fin.snoc w y ∈ V →
      ∃ W : Set ℝ, IsOpen W ∧ y ∈ W ∧ W ⊆ {y' | Fin.snoc w y' ∈ V} ∧
        ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun y' : ℝ ↦ h (Fin.snoc w y')) y ∧
        deriv (fun t : ℝ ↦ F (Fin.snoc w t) i₀) (h (Fin.snoc w y)) *
          deriv (fun y' : ℝ ↦ h (Fin.snoc w y')) y = 1 := by
    intro w y hyV
    obtain ⟨hC_y, hEq_y⟩ := hh_prop (Fin.snoc w y) hyV
    simp only [Fin.init_snoc, Fin.snoc_last] at hC_y hEq_y
    have hwB : w ∈ B := by simpa using hC_y.1
    set t₀ : ℝ := h (Fin.snoc w y)
    have ht₀ : t₀ ∈ Set.Ioo (a w) (b w) := ⟨by simpa using hC_y.2.1, by simpa using hC_y.2.2⟩
    let u : ℝ → ℝ := fun t ↦ F (Fin.snoc w t) i₀
    have hu_cd := (hF_cd w hwB i₀).contDiffAt (isOpen_Ioo.mem_nhds ht₀)
    have hdu_ne : deriv u t₀ ≠ 0 := fun h0 ↦ by
      have := hdu_ge1 w hwB t₀ ht₀; simp [u, h0] at this; linarith
    let L : ℝ ≃L[ℝ] ℝ := (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv u t₀) hdu_ne))
    have hr_ne : ((r + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by positivity
    have hu_hd : HasDerivAt u (deriv u t₀) t₀ := (hu_cd.differentiableAt hr_ne).hasDerivAt
    have hu_hfd : HasFDerivAt u (L : ℝ →L[ℝ] ℝ) t₀ := by
      convert hu_hd.hasFDerivAt using 1; ext; simp [L]
    let φ := hu_cd.toOpenPartialHomeomorph u hu_hfd hr_ne
    let W : Set ℝ := φ.target ∩ φ.symm ⁻¹' Set.Ioo (a w) (b w)
    have hWo : IsOpen W := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_Ioo
    have hyW : y ∈ W := ⟨hEq_y ▸ hu_cd.image_mem_toOpenPartialHomeomorph_target hu_hfd hr_ne,
      by simpa [show φ.symm y = t₀ from
        hEq_y ▸ hu_cd.localInverse_apply_image hu_hfd hr_ne] using ht₀⟩
    have hφr : ∀ {y'}, y' ∈ W → u (φ.symm y') = y' := fun hy' ↦ by
      have h1 : φ (φ.symm _) = _ := φ.right_inv hy'.1
      rwa [hu_cd.toOpenPartialHomeomorph_coe hu_hfd hr_ne] at h1
    have hW_sub : W ⊆ {y' | Fin.snoc w y' ∈ V} := fun y' hy' ↦ ⟨φ.symm y',
      by simp only [projC, Fin.init_snoc, Fin.snoc_last]
         exact ⟨by simpa using hwB, by simpa using hy'.2.1, by simpa using hy'.2.2⟩,
      by simpa only [projC, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] using hφr hy'⟩
    have hev : (fun y' : ℝ ↦ h (Fin.snoc w y')) =ᶠ[𝓝 y] hu_cd.localInverse hu_hfd hr_ne := by
      filter_upwards [hWo.mem_nhds hyW] with y' hy'
      obtain ⟨hC', hEq'⟩ := hh_prop (Fin.snoc w y') (hW_sub hy')
      simp only [Fin.init_snoc, Fin.snoc_last] at hC' hEq'
      exact hinj w hwB ⟨by simpa using hC'.2.1, by simpa using hC'.2.2⟩ hy'.2
        (hEq'.trans (hφr hy').symm)
    have hh_cd : ContDiffAt ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun y' : ℝ ↦ h (Fin.snoc w y')) y := by
      have hloc := hu_cd.to_localInverse hu_hfd hr_ne
      rw [hEq_y] at hloc; exact hloc.congr_of_eventuallyEq hev
    refine ⟨W, hWo, hyW, hW_sub, hh_cd, ?_⟩
    have hcomp : HasDerivAt (fun y' : ℝ ↦ u (h (Fin.snoc w y')))
        (deriv u t₀ * deriv (fun y' : ℝ ↦ h (Fin.snoc w y')) y) y := by
      simpa only [Function.comp_def] using hu_hd.comp y (hh_cd.differentiableAt hr_ne).hasDerivAt
    have hid : (fun y' : ℝ ↦ u (h (Fin.snoc w y'))) =ᶠ[𝓝 y] id := by
      filter_upwards [hWo.mem_nhds hyW] with y' hy'
      simpa [u, Fin.init_snoc, Fin.snoc_last] using (hh_prop (Fin.snoc w y') (hW_sub hy')).2
    exact (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id y)
  let Ftilde : (Fin (p + 1) → ℝ) → (Fin k → ℝ) := fun z ↦ F (Fin.snoc (Fin.init z) (h z))
  have hFtilde_def : D.IsDefinableMap V Ftilde :=
    hF.comp ⟨hV_def, fun i ↦ Fin.lastCases (hh_def.congr fun _ _ ↦ by simp)
      (fun j ↦ (IsDefinableFun.proj hV_def j.castSucc).congr fun _ _ ↦ by simp [Fin.init]) i⟩
      fun z hz ↦ (hh_prop z hz).1
  refine (exists_uniform_reparam_lip1 hr hFtilde_def
    (fun z hz ↦ by obtain ⟨hCz, hEqz⟩ := hh_prop z hz; rw [← hEqz]
                   exact (mem_posUnitCube_iff.mp (hF_cube _ hCz)) i₀)
    (fun w ↦ isOpen_iff_mem_nhds.mpr fun y hy ↦ by
      obtain ⟨_, hWo, hyW, hWsub, _, _⟩ := hinv_loc w y hy
      exact Filter.mem_of_superset (hWo.mem_nhds hyW) hWsub)
    (fun z hz ↦ hF_cube _ (hh_prop z hz).1)
    (fun w i y hy ↦ by
      obtain ⟨_, _, _, _, hh_cd, _⟩ := hinv_loc w y hy
      obtain ⟨hCy, _⟩ := hh_prop (Fin.snoc w y) hy; simp only [Fin.init_snoc] at hCy
      have hcomp := ((hF_cd w (by simpa using hCy.1) i).contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by simpa using hCy.2.1, by simpa using hCy.2.2⟩)).comp y hh_cd
      exact (show ContDiffAt ℝ _ (fun y' : ℝ ↦ Ftilde (Fin.snoc w y') i) y from by
        simpa [Ftilde, Fin.init_snoc, Function.comp_def] using hcomp).contDiffWithinAt)
    (fun w y hy i ↦ by
      obtain ⟨_, _, _, _, hh_cd, hchain⟩ := hinv_loc w y hy
      obtain ⟨hCy, _⟩ := hh_prop (Fin.snoc w y) hy; simp only [Fin.init_snoc] at hCy
      have hwB : w ∈ B := by simpa using hCy.1
      have ht_Ioo : h (Fin.snoc w y) ∈ Set.Ioo (a w) (b w) :=
        ⟨by simpa using hCy.2.1, by simpa using hCy.2.2⟩
      have hcomp : HasDerivAt (fun y' : ℝ ↦ Ftilde (Fin.snoc w y') i)
          (deriv (fun t ↦ F (Fin.snoc w t) i) (h (Fin.snoc w y)) *
            deriv (fun y' : ℝ ↦ h (Fin.snoc w y')) y) y := by
        simpa only [Ftilde, Fin.init_snoc, Function.comp_def] using
          (((hF_cd w hwB i).contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)).differentiableAt
            (by positivity)).hasDerivAt.comp y (hh_cd.differentiableAt (by positivity)).hasDerivAt
      have hinv : |deriv (fun y' : ℝ ↦ h (Fin.snoc w y')) y| =
          |deriv (fun t ↦ F (Fin.snoc w t) i₀) (h (Fin.snoc w y))|⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [abs_mul] using congrArg abs hchain)
      rw [hcomp.deriv, abs_mul, hinv, ← div_eq_mul_inv,
        div_le_one (by linarith [hdu_ge1 w hwB _ ht_Ioo])]
      exact hdom w hwB _ ht_Ioo i)).of_eq (by
    ext z; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨y, hyV, hEq⟩
      obtain ⟨hCy, _⟩ := hh_prop (Fin.snoc (splitLeft z) y) hyV; simp only [Fin.init_snoc] at hCy
      exact ⟨h (Fin.snoc (splitLeft z) y), hCy, by simpa [Ftilde, Fin.init_snoc] using hEq⟩
    · rintro ⟨t, htC, hEq⟩
      let y : ℝ := F (Fin.snoc (splitLeft z) t) i₀
      have hyV : Fin.snoc (splitLeft z) y ∈ V :=
        ⟨t, by simpa [R, C, projC, y] using htC, by simp [projC, y]⟩
      obtain ⟨hCy, hEqy⟩ := hh_prop (Fin.snoc (splitLeft z) y) hyV
      simp only [Fin.init_snoc, Fin.snoc_last] at hCy hEqy
      have hht : h (Fin.snoc (splitLeft z) y) = t := hinj (splitLeft z) (by simpa using htC.1)
        ⟨by simpa using hCy.2.1, by simpa using hCy.2.2⟩
        ⟨by simpa using htC.2.1, by simpa using htC.2.2⟩ hEqy
      exact ⟨y, hyV, by simpa [Ftilde, Fin.init_snoc, hht] using hEq⟩)

/-- **Uniform 1D $C^r$ Reparameterization of a Definable Family of Functions**: given any
`D`-definable map $f : U \to (0, 1)^n$ on a `D`-definable set $U \subseteq \mathbb{R}^p \times
(0, 1)$, its graph family $\{(w, (t, f(w, t))) : (w, t) \in U\} \subseteq \mathbb{R}^p \times
(0, 1)^{n + 1}$ admits a uniform definable $C^r$ $1$-reparameterization in `D`. -/
theorem exists_uniform_reparam_oneDim_fun (D : OMinimalStructure) (r p n : ℕ)
    {U : Set (Fin (p + 1) → ℝ)} {f : (Fin (p + 1) → ℝ) → (Fin n → ℝ)}
    (hf : D.IsDefinableMap U f) (hU : ∀ z ∈ U, z (Fin.last p) ∈ Set.Ioo (0 : ℝ) 1)
    (hf_cube : ∀ z ∈ U, f z ∈ posUnitCube n) :
    HasUniformReparameterization D r 1
      {z : Fin (p + (n + 1)) → ℝ |
        ∃ t : ℝ, Fin.snoc (splitLeft z) t ∈ U ∧
          splitRight z = Fin.cons t (f (Fin.snoc (splitLeft z) t))} := by
  classical
  suffices hmain : ∀ r' : ℕ, 1 ≤ r' → HasUniformReparameterization D r' 1
      {z : Fin (p + (n + 1)) → ℝ | ∃ t : ℝ, Fin.snoc (splitLeft z) t ∈ U ∧
        splitRight z = Fin.cons t (f (Fin.snoc (splitLeft z) t))} from
    (hmain (max r 1) (le_max_right r 1)).of_le (le_max_left r 1)
  intro r' hr'
  let F : (Fin (p + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z ↦ Fin.cons (z (Fin.last p)) (f z)
  have hF_def : D.IsDefinableMap U F := ⟨hf.1, fun i ↦ Fin.cases
    ((IsDefinableFun.proj hf.1 (Fin.last p)).congr fun _ _ ↦ by simp [F])
    (fun j ↦ (hf.2 j).congr fun _ _ ↦ by simp [F]) i⟩
  have hF_cube : ∀ z ∈ U, F z ∈ posUnitCube (n + 1) := fun z hz ↦
    mem_posUnitCube_iff.mpr fun i ↦ Fin.cases (by simpa [F] using hU z hz)
      (fun j ↦ by simpa [F] using (mem_posUnitCube_iff.mp (hf_cube z hz)) j) i
  rw [show {z : Fin (p + (n + 1)) → ℝ | ∃ t, Fin.snoc (splitLeft z) t ∈ U ∧
      splitRight z = Fin.cons t (f (Fin.snoc (splitLeft z) t))} = fiberImg U F from by
    ext z; simp [F]]
  obtain ⟨𝒟, h𝒟, hcompatU, _, hcellFun⟩ := exists_cellPartition_smooth_fin_nat (D := D) (r' + 1)
    {U} (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hf.1)
    (fun _ : Fin (n + 1) ↦ U) (fun i z ↦ F z i) (fun i ↦ hF_def.2 i)
  rw [← biUnion_cellPartition_image_eq h𝒟
    (fun C hC ↦ hcompatU C hC U (Finset.mem_singleton_self U)) F]
  refine HasUniformReparameterization.biUnion_finset (𝒟.filter (· ⊆ U)) fun C hC ↦ ?_
  obtain ⟨hC𝒟, hCU⟩ := Finset.mem_filter.mp hC
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
  have hFC_def : D.IsDefinableMap C F :=
    ⟨hCcell.isDefinable, fun i ↦ (hF_def.2 i).restrict hCcell.isDefinable hCU⟩
  rcases isSmoothCell_last_bounded_cases hCcell (fun z hz ↦ hU z (hCU hz)) with
      ⟨B, c, hB, hc, rfl⟩ | ⟨B, a, b, hB, ha, hb, hab, hC_eq⟩
  · exact hasUniformReparam_graphCell_image hB hc rfl hFC_def fun z hz ↦ hF_cube z (hCU hz)
  · have hFC_cd : ∀ (w : Fin p → ℝ) (i : Fin (n + 1)), ContDiffOn ℝ ((r' + 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ F (Fin.snoc w t) i) {t | Fin.snoc w t ∈ C} := fun w i ↦ by
      have hcd := (IsSmoothCell.isCellFunOn_fiber_left (hcellFun C hC𝒟 τ hCcell i hCU) w).contDiffOn
      rw [show (fun t : ℝ ↦ F (Fin.snoc w t) i) =
          (fun u : Fin 1 → ℝ ↦ F (Fin.append w u) i) ∘ (fun t _ ↦ t) from
        funext fun t ↦ by simp [append_fin1_eq_snoc]]
      exact hcd.comp ((contDiff_pi.mpr fun _ ↦ contDiff_id).of_le le_top).contDiffOn
        fun _ ht ↦ by simpa [append_fin1_eq_snoc] using ht
    have hder := fun i : Fin (n + 1) ↦
      iterLastDeriv_definable_and_eq (isOpen_band_fiber hC_eq) (hFC_def.2 i)
        (fun w ↦ hFC_cd w i) 1 (by omega)
    let g : Fin (n + 1) → (Fin (p + 1) → ℝ) → ℝ := fun i ↦ iterLastDeriv 1 (fun z ↦ F z i)
    let sgn : Bool → ℝ := fun s ↦ if s then 1 else -1
    let C₀ : Set (Fin (p + 1) → ℝ) := {z ∈ C | ∀ i : Fin (n + 1), |g i z| ≤ 1}
    let Cdom : Bool × Fin (n + 1) → Set (Fin (p + 1) → ℝ) := fun q ↦
      {z ∈ C | 1 ≤ sgn q.1 * g q.2 z ∧ ∀ i : Fin (n + 1), |g i z| ≤ sgn q.1 * g q.2 z}
    obtain ⟨𝒟', h𝒟', hcompat'⟩ := exists_cellPartition_smooth_nat (D := D) 0
      (insert C (insert C₀ (Finset.univ.image Cdom))) fun A hA ↦ by
        rcases Finset.mem_insert.mp hA with rfl | h1
        · exact hCcell.isDefinable
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact (hCcell.isDefinable.inter (IsDefinable.iInter_fin fun i ↦
              IsDefinable.le_fun (hder i).1.abs (IsDefinableFun.const hCcell.isDefinable 1))).of_eq
              (by ext z; simp only [C₀, mem_inter_iff, mem_iInter, mem_ofPred_eq]
                  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun i ↦ (h i).2⟩,
                    fun ⟨hz, h⟩ ↦ ⟨hz, fun i ↦ ⟨hz, h i⟩⟩⟩)
          · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2
            have hsg := (IsDefinableFun.const hCcell.isDefinable (sgn q.1)).mul (hder q.2).1
            exact ((IsDefinable.le_fun (IsDefinableFun.const hCcell.isDefinable 1) hsg).inter
              (IsDefinable.iInter_fin fun i ↦ IsDefinable.le_fun (hder i).1.abs hsg)).of_eq
              (by ext z; simp only [Cdom, mem_inter_iff, mem_iInter, mem_ofPred_eq]
                  exact ⟨fun ⟨⟨hz, h1⟩, ha⟩ ↦ ⟨hz, h1, fun i ↦ (ha i).2⟩,
                    fun ⟨hz, h1, ha⟩ ↦ ⟨⟨hz, h1⟩, fun i ↦ ⟨hz, ha i⟩⟩⟩)
    rw [← biUnion_cellPartition_image_eq h𝒟'
      (fun C' hC' ↦ hcompat' C' hC' C (Finset.mem_insert_self _ _)) F]
    refine HasUniformReparameterization.biUnion_finset (𝒟'.filter (· ⊆ C)) fun C' hC' ↦ ?_
    obtain ⟨hC'𝒟, hC'C⟩ := Finset.mem_filter.mp hC'
    obtain ⟨τ', hC'cell⟩ := h𝒟'.1 C' hC'𝒟
    have hFC'_def : D.IsDefinableMap C' F :=
      ⟨hC'cell.isDefinable, fun i ↦ (hFC_def.2 i).restrict hC'cell.isDefinable hC'C⟩
    rcases isSmoothCell_last_bounded_cases hC'cell (fun z hz ↦ hU z (hCU (hC'C hz))) with
        ⟨B', c', hB', hc', rfl⟩ | ⟨B', a', b', hB', ha', hb', hab', rfl⟩
    · exact hasUniformReparam_graphCell_image hB' hc' rfl hFC'_def
        fun z hz ↦ hF_cube z (hCU (hC'C hz))
    · have hFC'_cd := fun w i ↦
        (hFC_cd w i).mono (t := {t | Fin.snoc w t ∈ bandSet B' a' b'}) fun _ ht ↦ hC'C ht
      obtain ⟨z₀, hz₀⟩ := hC'cell.nonempty
      by_cases h0 : z₀ ∈ C₀
      · have hC'0 : bandSet B' a' b' ⊆ C₀ := (hcompat' _ hC'𝒟 C₀
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).resolve_right
          fun hd ↦ Set.disjoint_left.mp hd hz₀ h0
        exact exists_uniform_reparam_lip1 hr' hFC'_def (fun z hz ↦ hU z (hCU (hC'C hz)))
          (isOpen_band_fiber rfl) (fun z hz ↦ hF_cube z (hCU (hC'C hz))) hFC'_cd
          fun w t ht i ↦ by
            rw [← iteratedDeriv_one, ← (hder i).2 w t (hC'C ht)]; exact (hC'0 ht).2 i
      · obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |g i z₀|)
          ⟨(0 : Fin (n + 1)), Finset.mem_univ _⟩
        have hi₀_gt1 : 1 < |g i₀ z₀| := by
          by_contra hle; push Not at hle
          exact h0 ⟨hC'C hz₀, fun i ↦ (hi₀_max i (Finset.mem_univ i)).trans hle⟩
        let s : Bool := decide (0 ≤ g i₀ z₀)
        have hsg_eq : sgn s * g i₀ z₀ = |g i₀ z₀| := by
          dsimp only [s, sgn]; split_ifs with h
          · rw [one_mul, abs_of_nonneg (of_decide_eq_true h)]
          · rw [neg_one_mul, abs_of_neg (not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr h)))]
        have hC'_sub : bandSet B' a' b' ⊆ Cdom (s, i₀) := (hcompat' _ hC'𝒟 (Cdom (s, i₀))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem Cdom (Finset.mem_univ (s, i₀)))))).resolve_right
          fun hd ↦ Set.disjoint_left.mp hd hz₀
            ⟨hC'C hz₀, hsg_eq ▸ hi₀_gt1.le, fun i ↦ hsg_eq ▸ hi₀_max i (Finset.mem_univ i)⟩
        have hmemC' : ∀ w ∈ B', ∀ t ∈ Set.Ioo (a' w) (b' w), Fin.snoc w t ∈ bandSet B' a' b' :=
          fun w hw t ht ↦ ⟨by simpa using hw, by simpa using ht.1, by simpa using ht.2⟩
        refine exists_uniform_reparam_swap hr' hFC'_def (fun z hz ↦ hF_cube z (hCU (hC'C hz)))
          (fun w hw i ↦ (hFC'_cd w i).mono fun t ht ↦ hmemC' w hw t ht) i₀ ?_ fun w hw t ht i ↦ ?_
        · cases hs : s
          · exact Or.inr fun w hw t ht ↦ by
              have h1 := (hC'_sub (hmemC' w hw t ht)).2.1
              simp only [hs, sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at h1
              rw [← iteratedDeriv_one, ← (hder i₀).2 w t (hC'C (hmemC' w hw t ht))]; linarith
          · exact Or.inl fun w hw t ht ↦ by
              have h1 := (hC'_sub (hmemC' w hw t ht)).2.1
              simp only [hs, sgn, ↓reduceIte, one_mul] at h1
              rwa [← iteratedDeriv_one, ← (hder i₀).2 w t (hC'C (hmemC' w hw t ht))]
        · rw [← iteratedDeriv_one, ← (hder i).2 w t (hC'C (hmemC' w hw t ht)),
            ← iteratedDeriv_one, ← (hder i₀).2 w t (hC'C (hmemC' w hw t ht))]
          have h2 := (hC'_sub (hmemC' w hw t ht)).2.2 i
          cases hs : s <;> simp only [hs, sgn, Bool.false_eq_true, ↓reduceIte, one_mul,
            neg_one_mul] at h2
          · exact h2.trans (neg_le_abs _)
          · exact h2.trans (le_abs_self _)

/-! ### Section 5: Main Theorems — 0D and 1D Uniform Definable $C^r$ Reparameterization -/

private lemma hasUniformReparam_of_zeroCells {D : OMinimalStructure} {r m d p n : ℕ}
    {X : Set (Fin (p + n) → ℝ)} (hX : D.IsDefinable X) (hdim : HasFiberDimLe D d X)
    (hcell : ∀ (τ : CellType (p + n)) (C : Set (Fin (p + n) → ℝ)),
      D.IsSmoothCell 0 τ C → C ⊆ X → (CellType.rightSuffix (p := p) (n := n) τ).dim ≤ d →
        HasUniformReparameterization D r m C) :
    HasUniformReparameterization D r m X := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := exists_cellPartition_zero (D := D) {X}
    (fun _ hA ↦ (Finset.mem_singleton.mp hA) ▸ hX)
  rw [← biUnion_cellPartition_filter_eq h𝒟
    (fun C hC ↦ hcompat C hC X (Finset.mem_singleton_self X))]
  refine HasUniformReparameterization.biUnion_finset (𝒟.filter (· ⊆ X)) fun C hC ↦ ?_
  obtain ⟨hC𝒟, hCX⟩ := Finset.mem_filter.mp hC
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟; obtain ⟨z₀, hz₀⟩ := hCcell.nonempty
  exact hcell τ C hCcell hCX ((hasFiberDimLe_iff.mp hdim) (splitLeft z₀) _ _
    (hCcell.fiber_left (splitLeft z₀)
      ⟨splitRight z₀, by simpa [append_splitLeft_splitRight] using hz₀⟩) fun _ hy ↦ hCX hy)

private lemma hasUniformReparam_zeroDim_cell {D : OMinimalStructure} {r p n : ℕ}
    {τ : CellType (p + n)} {C : Set (Fin (p + n) → ℝ)}
    (hC : D.IsSmoothCell 0 τ C) (hdim : (CellType.rightSuffix (p := p) (n := n) τ).dim = 0)
    (hcube : ∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ C → y ∈ posUnitCube n) :
    HasUniformReparameterization D r 0 C := by
  let P : Set (Fin p → ℝ) := {w | ∃ y : Fin n → ℝ, Fin.append w y ∈ C}
  have hP : D.IsDefinable P := hC.isDefinable.exists_append
  obtain ⟨s, hs_univ, hs_mem⟩ := exists_definableMap_skolem hC.isDefinable
  let Φ : (Fin (p + 0) → ℝ) → (Fin n → ℝ) := fun z ↦ s (splitLeft z)
  refine hasUniformReparameterization_iff.mpr
    ⟨1, fun _ ↦ P, fun _ ↦ Φ, fun _ ↦ hP, fun _ ↦ ?_, fun _ w hw ↦ ?_, fun w y hy ↦ ?_⟩
  · have hdom : D.IsDefinable {z : Fin (p + 0) → ℝ |
        (fun a ↦ z (Fin.castAdd 0 a)) ∈ P ∧ (fun b ↦ z (Fin.natAdd p b)) ∈ posUnitCube 0} :=
      hP.preimage_splitLeft.inter (isDefinable_posUnitCube D 0).preimage_splitRight
    exact hs_univ.comp ⟨hdom, fun a ↦ IsDefinableFun.proj hdom (Fin.castAdd 0 a)⟩
      (fun _ _ ↦ Set.mem_univ _)
  · rw [show (fun t : Fin 0 → ℝ ↦ Φ (Fin.append w t)) = fun _ ↦ s w from
      funext fun _ ↦ by simp [Φ, splitLeft_append]]
    exact ⟨IsSmoothBoundedParam.const zero_le_one fun i ↦
      (abs_lt_one_of_mem_posUnitCube (hcube w (s w) (hs_mem w hw)) i).le, fun _ _ ↦ hs_mem w hw⟩
  · exact Set.mem_iUnion₂.mpr ⟨0, ⟨y, hy⟩, Fin.elim0, by simp, by
      change s (splitLeft (p := p) (n := 0) (Fin.append w Fin.elim0)) = y
      rw [splitLeft_append]
      exact (hC.fiber_left w ⟨y, hy⟩).injOn_openProj (hs_mem w ⟨y, hy⟩) hy
        (funext fun i ↦ Fin.elim0 (Fin.cast hdim i))⟩

/-- **Zero-Dimensional Uniform Definable $C^r$ Reparameterization**: every `D`-definable family
$X \subseteq \mathbb{R}^{p + n}$ of fiber dimension $0$ with fibers contained in $(0, 1)^n$
admits a uniform definable $C^r$ $0$-reparameterization in `D`. -/
theorem exists_uniform_reparam_zeroDim (D : OMinimalStructure) (r p n : ℕ)
    {X : Set (Fin (p + n) → ℝ)} (hX : D.IsDefinable X) (hdim : HasFiberDimLe D 0 X)
    (hcube : ∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) :
    HasUniformReparameterization D r 0 X :=
  hasUniformReparam_of_zeroCells hX hdim fun _ _ hCcell hCX hle ↦
    hasUniformReparam_zeroDim_cell hCcell (Nat.le_zero.mp hle) fun w y hy ↦ hcube w y (hCX hy)

/-- **One-Dimensional Uniform Definable $C^r$ Yomdin–Gromov Reparameterization**: every
`D`-definable family $X \subseteq \mathbb{R}^{p + n}$ of fiber dimension at most $1$ with fibers
contained in $(0, 1)^n$ admits a uniform definable $C^r$ $1$-reparameterization in `D`. -/
theorem exists_uniform_reparam_oneDim (D : OMinimalStructure) (r p n : ℕ)
    {X : Set (Fin (p + n) → ℝ)} (hX : D.IsDefinable X) (hdim : HasFiberDimLe D 1 X)
    (hcube : ∀ (w : Fin p → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X → y ∈ posUnitCube n) :
    HasUniformReparameterization D r 1 X :=
  hasUniformReparam_of_zeroCells hX hdim fun τ C hCcell hCX hdim_le1 ↦ by
    let σ : CellType n := CellType.rightSuffix (p := p) (n := n) τ
    by_cases hdim0 : σ.dim = 0
    · exact (hasUniformReparam_zeroDim_cell hCcell hdim0
        fun w y hy ↦ hcube w y (hCX hy)).mono_dim (Nat.zero_le 1)
    · have hdim1 : σ.dim = 1 := by dsimp only [σ] at hdim0 ⊢; omega
      let k₀ : Fin n := σ.coordIdx ⟨0, by omega⟩
      let S : Set (Fin ((p + 1) + n) → ℝ) :=
        {u | Fin.append (Fin.init (splitLeft u)) (splitRight u) ∈ C ∧
          splitRight u k₀ = splitLeft u (Fin.last p)}
      have hS_def : D.IsDefinable S := by
        let idx : Fin (p + n) → Fin ((p + 1) + n) :=
          Fin.addCases (fun a ↦ Fin.castAdd n a.castSucc) (fun b ↦ Fin.natAdd (p + 1) b)
        have hS₁ : D.IsDefinable {u : Fin ((p + 1) + n) → ℝ |
            Fin.append (Fin.init (splitLeft u)) (splitRight u) ∈ C} :=
          (hCcell.isDefinable.preimage_coord idx).of_eq (Set.ext fun u ↦ iff_of_eq <|
            congrArg (· ∈ C) (by ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
              simp [idx, splitLeft_apply, splitRight_apply, Fin.init, Fin.append_left,
                Fin.append_right]))
        exact hS₁.inter ((IsDefinable.eq_coord D (Fin.natAdd (p + 1) k₀)
          (Fin.castAdd n (Fin.last p))).of_eq (by ext u; rfl))
      let U : Set (Fin (p + 1) → ℝ) := {z | ∃ y : Fin n → ℝ, Fin.append z y ∈ S}
      obtain ⟨f, hf_univ, hf_mem⟩ := exists_definableMap_skolem hS_def
      have hf_prop : ∀ z ∈ U, Fin.append (Fin.init z) (f z) ∈ C ∧ f z k₀ = z (Fin.last p) :=
        fun z hz ↦ by simpa [S, splitLeft_append, splitRight_append] using hf_mem z hz
      obtain ⟨K, P, Φ, hP, hΦ, hbd, hcovG⟩ := hasUniformReparameterization_iff.mp
        (exists_uniform_reparam_oneDim_fun D r p n
          ⟨hS_def.exists_append,
            fun i ↦ (hf_univ.2 i).restrict hS_def.exists_append (Set.subset_univ U)⟩
          (fun z hz ↦ (hf_prop z hz).2 ▸
            (mem_posUnitCube_iff.mp (hcube _ _ (hCX (hf_prop z hz).1))) k₀)
          (fun z hz ↦ hcube _ _ (hCX (hf_prop z hz).1)))
      refine hasUniformReparameterization_iff.mpr
        ⟨K, P, fun j z ↦ Fin.tail (Φ j z), hP,
          fun j ↦ ⟨(hΦ j).1, fun i ↦ ((hΦ j).2 i.succ).congr fun _ _ ↦ rfl⟩,
          fun j w hw ↦ ?_, fun w y hy ↦ ?_⟩
      · obtain ⟨hcd, hder⟩ := isSmoothBoundedParam_iff.mp (hbd j w hw).1
        refine ⟨isSmoothBoundedParam_iff.mpr ⟨contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mp hcd i.succ,
          fun d hd x hx i ↦ hder d hd x hx i.succ⟩, fun t ht ↦ ?_⟩
        obtain ⟨u, huU, hEq⟩ := (hbd j w hw).2 ht
        simp only [splitLeft_append, splitRight_append] at huU hEq
        change Fin.append w (Fin.tail (Φ j (Fin.append w t))) ∈ C
        rw [show Fin.tail (Φ j (Fin.append w t)) = f (Fin.snoc w u) by rw [hEq]; simp]
        simpa [Fin.init_snoc] using (hf_prop (Fin.snoc w u) huU).1
      · have hyU : Fin.snoc w (y k₀) ∈ U := ⟨y, by
          simp only [S, mem_ofPred_eq, splitLeft_append, splitRight_append, Fin.init_snoc,
            Fin.snoc_last]; exact ⟨hy, trivial⟩⟩
        have hf_eq : f (Fin.snoc w (y k₀)) = y := by
          obtain ⟨hfC, hfk⟩ := hf_prop (Fin.snoc w (y k₀)) hyU
          simp only [Fin.init_snoc, Fin.snoc_last] at hfC hfk
          exact (hCcell.fiber_left w ⟨y, hy⟩).injOn_openProj hfC hy (funext fun i ↦ by
            rw [show i = ⟨0, hdim1 ▸ Nat.zero_lt_one⟩ from
              Fin.ext (show i.1 = 0 by have hlt : i.1 < 1 := hdim1 ▸ i.2; omega)]; exact hfk)
        have hyG : Fin.cons (y k₀) y ∈ {v : Fin (n + 1) → ℝ |
            Fin.append w v ∈ {z : Fin (p + (n + 1)) → ℝ |
              ∃ t : ℝ, Fin.snoc (splitLeft z) t ∈ U ∧
                splitRight z = Fin.cons t (f (Fin.snoc (splitLeft z) t))}} :=
          ⟨y k₀, by simpa [splitLeft_append] using hyU,
            by simp [splitLeft_append, splitRight_append, hf_eq]⟩
        obtain ⟨j, hjw, t, ht, hjt⟩ := Set.mem_iUnion₂.mp (hcovG w hyG)
        exact Set.mem_iUnion₂.mpr ⟨j, hjw, t, ht, by simpa using congrArg Fin.tail hjt⟩

end OMinimalStructure

end PaperLib.Real
