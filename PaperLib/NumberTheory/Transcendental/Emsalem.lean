module

public import PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import PaperLib.NumberTheory.Transcendental.InterpolationDet
import PaperLib.NumberTheory.Transcendental.ToricZeroEstimate

/-!
# Emsalem's Hyperplane Theorem for Logarithms of Algebraic Numbers

This module formalizes Emsalem's hyperplane theorem for logarithms of algebraic numbers: for every
natural number $m$ and every $\mathbb{C}$-subspace $V \subseteq \mathbb{C}^m$ satisfying
$V \cap \mathbb{Q}^m = \{0\}$ (in particular, every $\mathbb{C}$-hyperplane of codimension $1$
meeting $\mathbb{Q}^m$ only at $0$), the $\mathbb{Q}$-vector space $V \cap \mathcal{L}^m$ is
finite-dimensional over $\mathbb{Q}$ and satisfies
$$\dim_{\mathbb{Q}}(V \cap \mathcal{L}^m) \le m(m - 1).$$

The proof proceeds by strong induction on $m$, combining:
- Laurent's one-variable exponential interpolation determinant (`InterpolationDet.lean`) to produce
  a nonzero polynomial $F_0 \in \mathbb{C}[x_1, \dots, x_m]$ vanishing on the exponential lattice
  box $\Gamma((m + 1) S)$ with $S = L^{2 m^2}$ and $D = m L^{2 m^2 (m - 1) + m}$, and
- the Moreau–Philippon projective Bézout zero estimate (`ToricZeroEstimate.lean`) to obtain
  $1 \le r \le m$ $\mathbb{Q}$-linearly independent integer characters whose kernel $W$ is a
  rational subspace of dimension $m - r$, reducing to $m' = m - r < m$ by strong induction.

We also prove the low-dimensional base cases $m = 1$ and $m = 2$, linear-functional and
linear-form corollaries, and the sharpness counterexample showing that the rational-hyperplane
hypothesis $V \cap \mathbb{Q}^m = \{0\}$ cannot be dropped.

## Main declarations

- `Complex.algebraicLogsInter`: the $\mathbb{Q}$-subspace $V \cap \mathcal{L}^m$ of vectors in
  $V \subseteq \mathbb{C}^m$ whose coordinates belong to `Complex.expAddChar.algebraicLogs`, with
  `Complex.algebraicLogsInter_def`, `Complex.mem_algebraicLogsInter`,
  `Complex.mem_algebraicLogsInter_iff_isAlgebraic`, and non-vacuity/non-tautology witnesses.
- `Complex.emsalem_hyperplane_not_linearIndependent`: any $m(m - 1) + 1$ vectors in
  $V \cap \mathcal{L}^m$ are $\mathbb{Q}$-linearly dependent when $V \cap \mathbb{Q}^m = \{0\}$.
- `Complex.emsalem_hyperplane_finite` and `Complex.emsalem_hyperplane_finrank_le`:
  finite-dimensionality over $\mathbb{Q}$ and dimension bound
  $\dim_{\mathbb{Q}}(V \cap \mathcal{L}^m) \le m(m - 1)$.
- `Complex.emsalem_ker_finrank_le` and `Complex.emsalem_linearForm_finrank_le`: specializations
  to kernels of linear functionals and vanishing sets of $\mathbb{Q}$-linearly independent
  complex linear forms.
- `Complex.emsalem_finrank_eq_zero_of_one`, `Complex.emsalem_finrank_le_two_of_two`, and
  `Complex.emsalem_rational_hyperplane_sharpness`: base cases $m = 1, 2$ and sharpness of
  $V \cap \mathbb{Q}^m = \{0\}$ via $V_{\mathrm{rat}} = \{(z_1, z_2) : z_1 - z_2 = 0\}$ and
  $\{(\log p, \log p) : p \text{ prime}\}$.
-/

@[expose] public section

namespace Complex

/-! ### Part 1: The $\mathbb{Q}$-Subspace $V \cap \mathcal{L}^m$ -/

/-- The $\mathbb{Q}$-subspace $V \cap \mathcal{L}^m$ of vectors in a complex subspace
$V \subseteq \mathbb{C}^m$ all of whose coordinates are logarithms of algebraic numbers. -/
noncomputable def algebraicLogsInter {m : ℕ} (V : Submodule ℂ (Fin m → ℂ)) :
    Submodule ℚ (Fin m → ℂ) :=
  V.restrictScalars ℚ ⊓ Submodule.pi Set.univ fun _ : Fin m ↦ expAddChar.algebraicLogs

/-- Definitional formula for `Complex.algebraicLogsInter`. -/
theorem algebraicLogsInter_def {m : ℕ} (V : Submodule ℂ (Fin m → ℂ)) :
    algebraicLogsInter V =
      V.restrictScalars ℚ ⊓ Submodule.pi Set.univ fun _ : Fin m ↦ expAddChar.algebraicLogs :=
  rfl

/-- Membership characterization for `Complex.algebraicLogsInter`. -/
@[simp, grind =]
theorem mem_algebraicLogsInter {m : ℕ} {V : Submodule ℂ (Fin m → ℂ)} {z : Fin m → ℂ} :
    z ∈ algebraicLogsInter V ↔ z ∈ V ∧ ∀ i : Fin m, z i ∈ expAddChar.algebraicLogs := by
  simp [algebraicLogsInter_def, Submodule.mem_pi]

/-- Membership in `Complex.algebraicLogsInter` expressed directly via algebraicity of
coordinate exponentials over $\mathbb{Q}$. -/
theorem mem_algebraicLogsInter_iff_isAlgebraic {m : ℕ} {V : Submodule ℂ (Fin m → ℂ)}
    {z : Fin m → ℂ} :
    z ∈ algebraicLogsInter V ↔
      z ∈ V ∧ ∀ i : Fin m, IsAlgebraic ℚ (Complex.exp (z i)) := by
  simp only [mem_algebraicLogsInter, AddChar.mem_algebraicLogs, expAddChar_apply]

/-! ### Part 2: Linear Algebra and Induction Helpers -/

section PrivateHelpers

private lemma finite_and_finrank_le_of_not_linearIndependent {K : Type*} [DivisionRing K]
    {M : Type*} [AddCommGroup M] [Module K M] {n : ℕ}
    (h : ∀ f : Fin (n + 1) → M, ¬ LinearIndependent K f) :
    Module.Finite K M ∧ Module.finrank K M ≤ n := by
  classical
  let b := Module.Basis.ofVectorSpace K M
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex K M) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (n + 1) ↪ Module.Basis.ofVectorSpaceIndex K M :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    exact h (b ∘ e) (b.linearIndependent.comp e e.injective)
  have : Fintype (Module.Basis.ofVectorSpaceIndex K M) := Fintype.ofFinite _
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b]
  by_contra hgt
  have hle : n + 1 ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex K M) := by omega
  let e : Fin (n + 1) → Module.Basis.ofVectorSpaceIndex K M :=
    (Fintype.equivFin _).symm ∘ Fin.castLE hle
  have he_inj : Function.Injective e :=
    (Fintype.equivFin _).symm.injective.comp (Fin.castLE_injective hle)
  exact h (b ∘ e) (b.linearIndependent.comp e he_inj)

private lemma exists_rat_rightInverse_of_linearIndependent_rows {r m : ℕ}
    (M : Matrix (Fin r) (Fin m) ℚ) (hli : LinearIndependent ℚ fun s : Fin r ↦ M s) :
    ∃ R : Matrix (Fin m) (Fin r) ℚ, M * R = 1 := by
  classical
  have hinj : Function.Injective (Matrix.mulVecLin (Matrix.transpose M)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hsum : ∑ s : Fin r, x s • M s = 0 := by
      funext i
      have hi := congr_fun hx i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hi
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hli x hsum)
  set U : Submodule ℚ (Fin m → ℚ) := LinearMap.range (Matrix.mulVecLin (Matrix.transpose M))
  obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
  let eU : (Fin r → ℚ) ≃ₗ[ℚ] U :=
    LinearEquiv.ofInjective (Matrix.mulVecLin (Matrix.transpose M)) hinj
  let L : (Fin m → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    eU.symm.toLinearMap.comp (Submodule.projectionOnto U U' hUU')
  have hLM : ∀ x : Fin r → ℚ, L ((Matrix.transpose M).mulVec x) = x := by
    intro x
    have hmem : (Matrix.transpose M).mulVec x ∈ U := ⟨x, rfl⟩
    have hproj : Submodule.projectionOnto U U' hUU' ((Matrix.transpose M).mulVec x) =
        ⟨(Matrix.transpose M).mulVec x, hmem⟩ :=
      Submodule.projectionOnto_apply_left hUU' ⟨(Matrix.transpose M).mulVec x, hmem⟩
    have heq : (⟨(Matrix.transpose M).mulVec x, hmem⟩ : U) = eU x := rfl
    simp only [L, LinearMap.comp_apply, hproj, heq, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  let R : Matrix (Fin m) (Fin r) ℚ := Matrix.transpose (LinearMap.toMatrix' L)
  refine ⟨R, ?_⟩
  have htrans : Matrix.transpose (M * R) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    ext s t
    have hcol : ((LinearMap.toMatrix' L) * Matrix.transpose M).mulVec
        (Pi.single (M := fun _ : Fin r ↦ ℚ) t 1) s =
        Pi.single (M := fun _ : Fin r ↦ ℚ) t 1 s := by
      rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      simpa using congr_fun (hLM (Pi.single t 1)) s
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hcol
  simpa using congrArg Matrix.transpose htrans

private lemma mulVec_rat_cast {r m : ℕ} (M : Matrix (Fin r) (Fin m) ℚ) (q : Fin m → ℚ) :
    (M.map (algebraMap ℚ ℂ)).mulVec (fun i ↦ (q i : ℂ)) =
      fun s ↦ ((M.mulVec q s : ℚ) : ℂ) := by
  funext s
  simp [Matrix.mulVec, dotProduct]

private lemma algebraicLogs_rat_linear_comb {m : ℕ} (c : Fin m → ℚ) {z : Fin m → ℂ}
    (hz : ∀ i, z i ∈ expAddChar.algebraicLogs) :
    (∑ i : Fin m, (c i : ℂ) * z i) ∈ expAddChar.algebraicLogs := by
  have hsum : ∑ i : Fin m, (c i : ℂ) * z i = ∑ i : Fin m, c i • z i :=
    Finset.sum_congr rfl fun i _ ↦ (Rat.smul_def (c i) (z i)).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (hz i)

private lemma exists_subset_linearIndependent_of_span {K : Type*} [DivisionRing K]
    {M : Type*} [AddCommGroup M] [Module K M] {N d : ℕ} (w : Fin N → M)
    (hdim : d ≤ Module.finrank K (Submodule.span K (Set.range w))) :
    ∃ idx : Fin d → Fin N, LinearIndependent K (fun j : Fin d ↦ w (idx j)) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range w)
  let W := Submodule.span K (Set.range w)
  have hs_mem : ∀ x : s, x.1 ∈ W := fun x ↦ Submodule.subset_span (hs_sub x.2)
  have hs_liW : LinearIndependent K (fun x : s ↦ (⟨x.1, hs_mem x⟩ : W)) :=
    hs_li.of_comp W.subtype
  have hs_topW : ⊤ ≤ Submodule.span K (Set.range fun x : s ↦ (⟨x.1, hs_mem x⟩ : W)) := by
    intro y _
    have hy : y.1 ∈ Submodule.span K s := by rw [hs_span]; exact y.2
    have hmap : Submodule.span K s =
        (Submodule.span K (Set.range fun x : s ↦ (⟨x.1, hs_mem x⟩ : W))).map W.subtype := by
      rw [Submodule.map_span]
      congr 1
      ext z
      constructor
      · intro hz
        exact ⟨⟨z, Submodule.subset_span (hs_sub hz)⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
        exact hz
    rw [hmap] at hy
    rcases hy with ⟨y', hy', hy'eq⟩
    exact Subtype.ext hy'eq ▸ hy'
  let bW := Module.Basis.mk hs_liW hs_topW
  have hfin_s : Finite s := by
    have hfin_range : (Set.range w).Finite := Set.finite_range w
    exact (hfin_range.subset hs_sub).to_subtype
  have : Fintype s := Fintype.ofFinite s
  have hcard : d ≤ Fintype.card s := by
    rwa [← Module.finrank_eq_card_basis bW]
  let e : Fin d → s := (Fintype.equivFin s).symm ∘ Fin.castLE hcard
  have he_inj : Function.Injective e :=
    (Fintype.equivFin s).symm.injective.comp (Fin.castLE_injective hcard)
  have hchoose : ∀ j : Fin d, ∃ k : Fin N, w k = (e j : M) := fun j ↦ hs_sub (e j).2
  refine ⟨fun j ↦ (hchoose j).choose, ?_⟩
  have hcomp : (fun j : Fin d ↦ w (hchoose j).choose) = fun j : Fin d ↦ (e j : M) :=
    funext fun j ↦ (hchoose j).choose_spec
  rw [hcomp]
  exact hs_li.comp e he_inj

private lemma pow_lt_pow_emsalem {m r L : ℕ} (hm : 2 ≤ m) (hrm : r ≤ m)
    (hL : m ^ m + 1 ≤ L) :
    (m * L ^ (2 * m ^ 2 * (m - 1) + m)) ^ r < (L ^ (2 * m ^ 2)) ^ (r * (m - 1) + 1) := by
  have hL_pos : 0 < L := by omega
  have hgap : 1 ≤ 2 * m ^ 2 - r * m := by
    have h1 : r * m ≤ m * m := Nat.mul_le_mul_right m hrm
    have h2 : m * m = m ^ 2 := (sq m).symm
    have h3 : 1 ≤ m ^ 2 := one_le_pow₀ (by omega)
    omega
  have hexp : r * (2 * m ^ 2 * (m - 1) + m) + (2 * m ^ 2 - r * m) =
      2 * m ^ 2 * (r * (m - 1) + 1) := by
    have hrm_le : r * m ≤ 2 * m ^ 2 := by
      have h1 : r * m ≤ m * m := Nat.mul_le_mul_right m hrm
      have h2 : m * m = m ^ 2 := (sq m).symm
      omega
    zify [hrm_le]
    ring
  have hmr_lt_L : m ^ r < L := by
    have h1 : m ^ r ≤ m ^ m := Nat.pow_le_pow_right (by omega) hrm
    omega
  have hmr_lt_gap : m ^ r < L ^ (2 * m ^ 2 - r * m) :=
    lt_of_lt_of_le hmr_lt_L (Nat.le_self_pow (by omega) L)
  calc (m * L ^ (2 * m ^ 2 * (m - 1) + m)) ^ r
      = m ^ r * L ^ (r * (2 * m ^ 2 * (m - 1) + m)) := by
        rw [mul_pow, ← pow_mul, mul_comm _ r]
    _ < L ^ (2 * m ^ 2 - r * m) * L ^ (r * (2 * m ^ 2 * (m - 1) + m)) :=
        Nat.mul_lt_mul_of_pos_right hmr_lt_gap (pow_pos hL_pos _)
    _ = L ^ (r * (2 * m ^ 2 * (m - 1) + m) + (2 * m ^ 2 - r * m)) := by
        rw [← pow_add, add_comm]
    _ = L ^ (2 * m ^ 2 * (r * (m - 1) + 1)) := by rw [hexp]
    _ = (L ^ (2 * m ^ 2)) ^ (r * (m - 1) + 1) := by rw [← pow_mul]

private lemma emsalem_step_r_eq_m {m N S D : ℕ}
    {V : Submodule ℂ (Fin m → ℂ)}
    (hV_rat : ∀ q : Fin m → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0)
    {v : Fin N → Fin m → ℂ} (hvV : ∀ k, v k ∈ V) (hv_li : LinearIndependent ℚ v)
    (a : Fin m → Fin m → ℤ) (ha_li : LinearIndependent ℚ fun s i ↦ (a s i : ℚ))
    (hcard_le : ∀ U : Finset (Fin N → ℕ), (∀ u ∈ U, ∀ k, u k < S) →
      Set.InjOn (fun (u : Fin N → ℕ) (s : Fin m) ↦
        Complex.exp (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (u k : ℂ) * v k i))
        (U : Set (Fin N → ℕ)) →
      U.card ≤ D ^ m) :
    S ^ N ≤ D ^ m := by
  classical
  let M : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun s i ↦ (a s i : ℚ)
  obtain ⟨R, hMR⟩ := exists_rat_rightInverse_of_linearIndependent_rows M ha_li
  have hRM : R * M = 1 := mul_eq_one_comm.mp hMR
  let M_C : Matrix (Fin m) (Fin m) ℂ := M.map (algebraMap ℚ ℂ)
  let R_C : Matrix (Fin m) (Fin m) ℂ := R.map (algebraMap ℚ ℂ)
  have hRM_C : R_C * M_C = 1 := by
    rw [← Matrix.map_mul, hRM, Matrix.map_one _ (map_zero _) (map_one _)]
  let emb : (Fin N → Fin S) ↪ (Fin N → ℕ) :=
    { toFun := fun u k ↦ (u k : ℕ)
      inj' := fun u₁ u₂ h ↦ funext fun k ↦ Fin.ext (congr_fun h k) }
  let U : Finset (Fin N → ℕ) := Finset.univ.map emb
  have hU_lt : ∀ u ∈ U, ∀ k, u k < S := by
    intro u hu k
    obtain ⟨u', -, rfl⟩ := Finset.mem_map.mp hu
    exact (u' k).isLt
  have hU_inj : Set.InjOn (fun (u : Fin N → ℕ) (s : Fin m) ↦
      Complex.exp (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (u k : ℂ) * v k i))
      (U : Set (Fin N → ℕ)) := by
    intro u₁ _ u₂ _ heq
    let z : Fin m → ℂ := ∑ k : Fin N, (((u₁ k : ℚ) - (u₂ k : ℚ)) • v k)
    have hzV : z ∈ V := by
      refine Submodule.sum_mem V fun k _ ↦ ?_
      have hsm : ((u₁ k : ℚ) - (u₂ k : ℚ)) • v k =
          ((((u₁ k : ℚ) - (u₂ k : ℚ)) : ℚ) : ℂ) • v k := by
        funext i
        simp [Rat.smul_def]
      rw [hsm]
      exact Submodule.smul_mem V _ (hvV k)
    have hAz : ∀ s : Fin m, ∃ n : ℤ,
        M_C.mulVec z s = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      intro s
      have hs := congr_fun heq s
      rw [Complex.exp_eq_exp_iff_exists_int] at hs
      obtain ⟨n, hn⟩ := hs
      refine ⟨n, ?_⟩
      have hdiff : M_C.mulVec z s =
          (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (u₁ k : ℂ) * v k i) -
            (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (u₂ k : ℂ) * v k i) := by
        simp only [M_C, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          eq_ratCast, Rat.cast_intCast, z, Finset.sum_apply, Pi.smul_apply, Rat.smul_def,
          Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [hdiff, hn]
      ring
    choose n hn using hAz
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hM_eq : M_C.mulVec z = c • (fun s : Fin m ↦ (((n s : ℚ) : ℂ))) := by
      funext s
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_intCast, hn s, c]
      ring
    have hz_eq :
        z = c • (fun i : Fin m ↦ ((R.mulVec (fun s ↦ (n s : ℚ)) i : ℚ) : ℂ)) := by
      calc z = (1 : Matrix (Fin m) (Fin m) ℂ).mulVec z := (Matrix.one_mulVec z).symm
        _ = (R_C * M_C).mulVec z := by rw [hRM_C]
        _ = R_C.mulVec (M_C.mulVec z) := (Matrix.mulVec_mulVec z R_C M_C).symm
        _ = R_C.mulVec (c • fun s ↦ ((n s : ℚ) : ℂ)) := by rw [hM_eq]
        _ = c • R_C.mulVec (fun s ↦ ((n s : ℚ) : ℂ)) := Matrix.mulVec_smul R_C c _
        _ = c • fun i ↦ ((R.mulVec (fun s ↦ (n s : ℚ)) i : ℚ) : ℂ) := by
            rw [mulVec_rat_cast]
    have hrat_mem :
        (fun i : Fin m ↦ ((R.mulVec (fun s ↦ (n s : ℚ)) i : ℚ) : ℂ)) ∈ V := by
      have hinv := Submodule.smul_mem V c⁻¹ hzV
      rw [hz_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
      exact hinv
    have hrat0 : R.mulVec (fun s ↦ (n s : ℚ)) = 0 := hV_rat _ hrat_mem
    have hz0 : z = 0 := by
      rw [hz_eq, hrat0]
      funext i
      simp
    have hzero := Fintype.linearIndependent_iff.mp hv_li _ hz0
    funext k
    have hk : (u₁ k : ℚ) = (u₂ k : ℚ) := sub_eq_zero.mp (hzero k)
    exact_mod_cast hk
  have hcardU : U.card = S ^ N := by
    simp [U]
  exact hcardU ▸ hcard_le U hU_lt hU_inj

private lemma emsalem_step_r_lt_m {m r S D : ℕ} (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hrm : r < m)
    (hS : 1 ≤ S)
    {V : Submodule ℂ (Fin m → ℂ)}
    (hV_rat : ∀ q : Fin m → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0)
    {v : Fin (m * (m - 1) + 1) → Fin m → ℂ} (hvV : ∀ k, v k ∈ V)
    (hv_log : ∀ k i, v k i ∈ expAddChar.algebraicLogs) (hv_li : LinearIndependent ℚ v)
    (a : Fin r → Fin m → ℤ) (ha_li : LinearIndependent ℚ fun s i ↦ (a s i : ℚ))
    (ih : ∀ (V' : Submodule ℂ (Fin (m - r) → ℂ)),
      (∀ q : Fin (m - r) → ℚ, (fun i ↦ (q i : ℂ)) ∈ V' → q = 0) →
      ∀ v' : Fin ((m - r) * ((m - r) - 1) + 1) → Fin (m - r) → ℂ,
        (∀ k, v' k ∈ V') → (∀ k i, v' k i ∈ expAddChar.algebraicLogs) →
        ¬ LinearIndependent ℚ v')
    (hcard_le : ∀ U : Finset (Fin (m * (m - 1) + 1) → ℕ), (∀ u ∈ U, ∀ k, u k < S) →
      Set.InjOn (fun (u : Fin (m * (m - 1) + 1) → ℕ) (s : Fin r) ↦
        Complex.exp (∑ i : Fin m, (a s i : ℂ) *
          ∑ k : Fin (m * (m - 1) + 1), (u k : ℂ) * v k i))
        (U : Set (Fin (m * (m - 1) + 1) → ℕ)) →
      U.card ≤ D ^ r) :
    S ^ (r * (m - 1) + 1) ≤ D ^ r := by
  classical
  let N : ℕ := m * (m - 1) + 1
  let m' : ℕ := m - r
  let M : Matrix (Fin r) (Fin m) ℚ := Matrix.of fun s i ↦ (a s i : ℚ)
  obtain ⟨R, hMR⟩ := exists_rat_rightInverse_of_linearIndependent_rows M ha_li
  let A_Q : (Fin m → ℚ) →ₗ[ℚ] (Fin r → ℚ) := M.mulVecLin
  let M_C : Matrix (Fin r) (Fin m) ℂ := M.map (algebraMap ℚ ℂ)
  let R_C : Matrix (Fin m) (Fin r) ℂ := R.map (algebraMap ℚ ℂ)
  have hMR_C : M_C * R_C = 1 := by
    rw [← Matrix.map_mul, hMR, Matrix.map_one _ (map_zero _) (map_one _)]
  let A_C : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ) := M_C.mulVecLin
  have hA_Q_surj : Function.Surjective A_Q := fun y ↦
    ⟨R.mulVec y, by simp [A_Q, Matrix.mulVec_mulVec, hMR]⟩
  have hA_C_surj : Function.Surjective A_C := fun y ↦
    ⟨R_C.mulVec y, by simp [A_C, Matrix.mulVec_mulVec, hMR_C]⟩
  let W_Q : Submodule ℚ (Fin m → ℚ) := LinearMap.ker A_Q
  let W_C : Submodule ℂ (Fin m → ℂ) := LinearMap.ker A_C
  have hW_Q_dim : Module.finrank ℚ W_Q = m' := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A_Q
    rw [LinearMap.range_eq_top.mpr hA_Q_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    exact Nat.eq_sub_of_add_eq' hrn
  have hW_C_dim : Module.finrank ℂ W_C = m' := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A_C
    rw [LinearMap.range_eq_top.mpr hA_C_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    exact Nat.eq_sub_of_add_eq' hrn
  -- Construct rational matrices `B_Q` (columns = basis of `W_Q`) and left inverse `P_Q`.
  let bW : Module.Basis (Fin m') ℚ W_Q := Module.finBasisOfFinrankEq ℚ W_Q hW_Q_dim
  obtain ⟨W_Q', hW_compl⟩ := Submodule.exists_isCompl W_Q
  let π_Q : (Fin m → ℚ) →ₗ[ℚ] (Fin m' → ℚ) :=
    (Finsupp.linearEquivFunOnFinite ℚ ℚ (Fin m')).toLinearMap.comp
      (bW.repr.toLinearMap.comp (Submodule.projectionOnto W_Q W_Q' hW_compl))
  let B_Q : Matrix (Fin m) (Fin m') ℚ := Matrix.of fun i j ↦ (bW j : Fin m → ℚ) i
  let P_Q : Matrix (Fin m') (Fin m) ℚ := LinearMap.toMatrix' π_Q
  have hPB : P_Q * B_Q = 1 := by
    ext j₁ j₂
    have hcol : (P_Q * B_Q).mulVec (Pi.single j₂ 1) j₁ =
        (Pi.single j₂ (1 : ℚ) : Fin m' → ℚ) j₁ := by
      rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      have hBcol : B_Q.mulVec (Pi.single j₂ 1) = (bW j₂ : Fin m → ℚ) := by
        funext i
        simp [B_Q]
      rw [hBcol]
      have hproj : Submodule.projectionOnto W_Q W_Q' hW_compl (bW j₂ : Fin m → ℚ) = bW j₂ :=
        Submodule.projectionOnto_apply_left hW_compl (bW j₂)
      simp only [π_Q, LinearMap.comp_apply, hproj, LinearEquiv.coe_coe,
        Finsupp.linearEquivFunOnFinite_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Pi.single_apply, eq_comm]
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hcol
  have hMB : M * B_Q = 0 := by
    ext s j
    have hcol : (M * B_Q).mulVec (Pi.single j 1) s = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hBcol : B_Q.mulVec (Pi.single j 1) = (bW j : Fin m → ℚ) := by
        funext i
        simp [B_Q]
      rw [hBcol]
      exact congr_fun (LinearMap.mem_ker.mp (bW j).2) s
    simpa [Matrix.mulVec_single_one] using hcol
  let Φ_C : (Fin m' → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    (B_Q.map (algebraMap ℚ ℂ)).mulVecLin
  let Ψ_C : (Fin m → ℂ) →ₗ[ℂ] (Fin m' → ℂ) :=
    (P_Q.map (algebraMap ℚ ℂ)).mulVecLin
  have hΨΦ : ∀ w : Fin m' → ℂ, Ψ_C (Φ_C w) = w := by
    intro w
    have hPB_C : P_Q.map (algebraMap ℚ ℂ) * B_Q.map (algebraMap ℚ ℂ) = 1 := by
      rw [← Matrix.map_mul, hPB, Matrix.map_one _ (map_zero _) (map_one _)]
    simp [Ψ_C, Φ_C, Matrix.mulVec_mulVec, hPB_C]
  have hΦ_range_le : LinearMap.range Φ_C ≤ W_C := by
    rintro z ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have hMB_C : M_C * B_Q.map (algebraMap ℚ ℂ) = 0 := by
      rw [← Matrix.map_mul, hMB, Matrix.map_zero _ (map_zero _)]
    simp [A_C, Φ_C, Matrix.mulVec_mulVec, hMB_C]
  have hΦ_inj : Function.Injective Φ_C := Function.LeftInverse.injective hΨΦ
  have hΦ_range_eq : LinearMap.range Φ_C = W_C := by
    refine Submodule.eq_of_le_of_finrank_eq hΦ_range_le ?_
    rw [LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_fin_fun, hW_C_dim]
  have hΦΨ_on_W : ∀ z ∈ W_C, Φ_C (Ψ_C z) = z := by
    intro z hz
    rw [← hΦ_range_eq] at hz
    rcases hz with ⟨w, rfl⟩
    rw [hΨΦ]
  -- Apply the strong induction hypothesis to `V' = V.comap Φ_C` in `ℂ^{m'}`.
  let V' : Submodule ℂ (Fin m' → ℂ) := V.comap Φ_C
  have hV'_rat : ∀ q : Fin m' → ℚ, (fun j ↦ (q j : ℂ)) ∈ V' → q = 0 := by
    intro q hq
    have hmemV : (B_Q.map (algebraMap ℚ ℂ)).mulVec (fun j ↦ (q j : ℂ)) ∈ V := hq
    rw [mulVec_rat_cast] at hmemV
    have hBq0 : B_Q.mulVec q = 0 := hV_rat _ hmemV
    calc q = (1 : Matrix (Fin m') (Fin m') ℚ).mulVec q := (Matrix.one_mulVec q).symm
      _ = (P_Q * B_Q).mulVec q := by rw [hPB]
      _ = P_Q.mulVec (B_Q.mulVec q) := (Matrix.mulVec_mulVec q P_Q B_Q).symm
      _ = 0 := by rw [hBq0, Matrix.mulVec_zero]
  have hV'_fin_dim : Module.Finite ℚ (algebraicLogsInter V') ∧
      Module.finrank ℚ (algebraicLogsInter V') ≤ m' * (m' - 1) := by
    refine finite_and_finrank_le_of_not_linearIndependent fun f hf ↦ ?_
    exact ih V' hV'_rat (fun k ↦ (f k : Fin m' → ℂ))
      (fun k ↦ (mem_algebraicLogsInter.mp (f k).2).1)
      (fun k ↦ (mem_algebraicLogsInter.mp (f k).2).2)
      (hf.map' (algebraicLogsInter V').subtype (Submodule.ker_subtype _))
  have : Module.Finite ℚ (algebraicLogsInter V') := hV'_fin_dim.1
  -- Bound `dim_ℚ (Γ ∩ W_C)` via `Ψ_C`.
  let Γ : Submodule ℚ (Fin m → ℂ) := Submodule.span ℚ (Set.range v)
  have hΓ_le_logs : Γ ≤ algebraicLogsInter V := by
    rw [Submodule.span_le]
    rintro z ⟨k, rfl⟩
    exact mem_algebraicLogsInter.mpr ⟨hvV k, hv_log k⟩
  have hΓ_dim : Module.finrank ℚ Γ = N := by
    have hfin := finrank_span_eq_card hv_li
    simpa [Γ, N] using hfin
  have : Module.Finite ℚ Γ := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  let A_Γ : Γ →ₗ[ℚ] (Fin r → ℂ) := (A_C.restrictScalars ℚ).comp Γ.subtype
  have hker_dim : Module.finrank ℚ (LinearMap.ker A_Γ) ≤ m' * (m' - 1) := by
    let ι_ker : LinearMap.ker A_Γ →ₗ[ℚ] algebraicLogsInter V' :=
      { toFun := fun x ↦ ⟨Ψ_C (x.1 : Fin m → ℂ), by
          have hxW : (x.1 : Fin m → ℂ) ∈ W_C := LinearMap.mem_ker.mp x.2
          have hxlog : (x.1 : Fin m → ℂ) ∈ algebraicLogsInter V := hΓ_le_logs x.1.2
          rw [mem_algebraicLogsInter] at hxlog ⊢
          refine ⟨?_, fun j ↦ ?_⟩
          · change Φ_C (Ψ_C (x.1 : Fin m → ℂ)) ∈ V
            rw [hΦΨ_on_W _ hxW]
            exact hxlog.1
          · simpa [Ψ_C, Matrix.mulVec, dotProduct] using
              algebraicLogs_rat_linear_comb (fun i ↦ P_Q j i) hxlog.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add Ψ_C _ _)
        map_smul' := fun c x ↦ Subtype.ext (by simp) }
    have hι_inj : Function.Injective ι_ker := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      have hψ : Ψ_C (x.1 : Fin m → ℂ) = Ψ_C (y.1 : Fin m → ℂ) := congrArg Subtype.val hxy
      have hxW : (x.1 : Fin m → ℂ) ∈ W_C := LinearMap.mem_ker.mp x.2
      have hyW : (y.1 : Fin m → ℂ) ∈ W_C := LinearMap.mem_ker.mp y.2
      rw [← hΦΨ_on_W _ hxW, ← hΦΨ_on_W _ hyW, hψ]
    exact (LinearMap.finrank_le_finrank_of_injective hι_inj).trans hV'_fin_dim.2
  -- Quotient by `K_π = (2πi ℚ)^r`.
  let K_π : Submodule ℚ (Fin r → ℂ) :=
    Submodule.span ℚ (Set.range fun s : Fin r ↦ Pi.single s (2 * (Real.pi : ℂ) * Complex.I))
  have hK_π_dim : Module.finrank ℚ K_π ≤ r := by
    calc Module.finrank ℚ K_π
        ≤ (Set.range fun s : Fin r ↦
            Pi.single s (2 * (Real.pi : ℂ) * Complex.I)).toFinset.card :=
          finrank_span_le_card _
      _ ≤ Fintype.card (Fin r) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = r := Fintype.card_fin r
  let ψ : Γ →ₗ[ℚ] (Fin r → ℂ) ⧸ K_π := K_π.mkQ.comp A_Γ
  have hrange_A_dim : N - m' * (m' - 1) ≤ Module.finrank ℚ (LinearMap.range A_Γ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A_Γ
    rw [hΓ_dim] at hrn
    omega
  have : Module.Finite ℚ (LinearMap.range A_Γ) := Module.Finite.range A_Γ
  let q_map : LinearMap.range A_Γ →ₗ[ℚ] (Fin r → ℂ) ⧸ K_π :=
    K_π.mkQ.comp (LinearMap.range A_Γ).subtype
  have hq_ker_dim : Module.finrank ℚ (LinearMap.ker q_map) ≤ r := by
    let ι_q : LinearMap.ker q_map →ₗ[ℚ] K_π :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx : K_π.mkQ x.1.1 = 0 := LinearMap.mem_ker.mp x.2
          exact (Submodule.Quotient.mk_eq_zero K_π).mp hx⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hι_q_inj : Function.Injective ι_q := fun x y h ↦ by
      have h1 : x.1.1 = y.1.1 := congrArg (fun z : K_π ↦ (z : Fin r → ℂ)) h
      exact Subtype.ext (Subtype.ext h1)
    have : Module.Finite ℚ K_π := Module.Finite.span_of_finite ℚ (Set.finite_range _)
    exact (LinearMap.finrank_le_finrank_of_injective hι_q_inj).trans hK_π_dim
  have hq_range_eq : LinearMap.range q_map = LinearMap.range ψ := by
    ext y
    simp only [LinearMap.mem_range, q_map, ψ, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨A_Γ x, ⟨x, rfl⟩⟩, rfl⟩
  let d_r : ℕ := r * (m - 1) + 1
  have hψ_dim : d_r ≤ Module.finrank ℚ (LinearMap.range ψ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker q_map
    rw [hq_range_eq] at hrn
    have harith : r * (m - 1) + 1 + m' * (m' - 1) + r ≤ N := by
      have hm1 : 1 ≤ m := by omega
      have hmr1 : 1 ≤ m - r := by omega
      dsimp only [N, m']
      zify [hm1, hrm.le, hmr1]
      have hprod : 0 ≤ (r : ℤ) * ((m : ℤ) - (r : ℤ) - 1) :=
        mul_nonneg (by omega) (by omega)
      linarith
    omega
  -- Extract `d_r = r * (m - 1) + 1` vectors from `v` linearly independent under `ψ`.
  let w_q : Fin N → (Fin r → ℂ) ⧸ K_π :=
    fun k ↦ ψ ⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hspan_wq : Submodule.span ℚ (Set.range w_q) = LinearMap.range ψ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y ⟨k, rfl⟩
      exact ⟨⟨v k, Submodule.subset_span ⟨k, rfl⟩⟩, rfl⟩
    · rintro y ⟨⟨x, hx⟩, rfl⟩
      induction hx using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨k, rfl⟩
        exact Submodule.subset_span ⟨k, rfl⟩
      | zero =>
        change ψ 0 ∈ _
        rw [map_zero]
        exact zero_mem _
      | add z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
        change ψ (⟨z₁, hz₁⟩ + ⟨z₂, hz₂⟩) ∈ _
        rw [map_add]
        exact add_mem ih₁ ih₂
      | smul c z hz ih =>
        change ψ (c • ⟨z, hz⟩) ∈ _
        rw [map_smul]
        exact Submodule.smul_mem _ c ih
  obtain ⟨idx, hidx_li⟩ :=
    exists_subset_linearIndependent_of_span (d := d_r) w_q (by rw [hspan_wq]; exact hψ_dim)
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ h
    exact hidx_li.injective (congrArg w_q h)
  -- Build the injective box `U ⊆ {0, ..., S - 1}^N` of size `S ^ d_r`.
  let embed : (Fin d_r → Fin S) → (Fin N → ℕ) := fun c k ↦
    if h : ∃ j : Fin d_r, idx j = k then (c h.choose : ℕ) else 0
  have hembed_at : ∀ (c : Fin d_r → Fin S) (j : Fin d_r), embed c (idx j) = (c j : ℕ) := by
    intro c j
    have hex : ∃ j' : Fin d_r, idx j' = idx j := ⟨j, rfl⟩
    simp only [embed, dite_eq_left hex]
    rw [hidx_inj hex.choose_spec]
  have hembed_inj : Function.Injective embed := by
    intro c₁ c₂ h
    funext j
    apply Fin.ext
    have hj := congr_fun h (idx j)
    rwa [hembed_at, hembed_at] at hj
  let U : Finset (Fin N → ℕ) := Finset.univ.map ⟨embed, hembed_inj⟩
  have hU_lt : ∀ u ∈ U, ∀ k, u k < S := by
    intro u hu k
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hu
    dsimp only [Function.Embedding.coeFn_mk, embed]
    split_ifs with h
    · exact (c h.choose).isLt
    · omega
  have hsum_embed : ∀ (c : Fin d_r → Fin S) (i : Fin m),
      ∑ k : Fin N, (embed c k : ℂ) * v k i =
        ∑ j : Fin d_r, ((c j : ℕ) : ℂ) * v (idx j) i := by
    intro c i
    have hsplit : ∑ k : Fin N, (embed c k : ℂ) * v k i =
        ∑ k ∈ Finset.univ.image idx, (embed c k : ℂ) * v k i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hno : ¬ ∃ j : Fin d_r, idx j = k := by
        rintro ⟨j, rfl⟩
        exact hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      simp [embed, hno]
    rw [hsplit, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hidx_inj h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hembed_at]
  have hU_inj : Set.InjOn (fun (u : Fin N → ℕ) (s : Fin r) ↦
      Complex.exp (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (u k : ℂ) * v k i))
      (U : Set (Fin N → ℕ)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu₂)
    dsimp only [Function.Embedding.coeFn_mk] at heq ⊢
    congr 1
    let coeff : Fin d_r → ℚ := fun j ↦ ((c₁ j : ℕ) : ℚ) - ((c₂ j : ℕ) : ℚ)
    let x_vec : Γ :=
      ∑ j : Fin d_r, coeff j • ⟨v (idx j), Submodule.subset_span ⟨idx j, rfl⟩⟩
    have hAx_mem : A_Γ x_vec ∈ K_π := by
      have hcoord : ∀ s : Fin r, ∃ n : ℤ,
          A_Γ x_vec s = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        intro s
        have hs := congr_fun heq s
        rw [Complex.exp_eq_exp_iff_exists_int] at hs
        obtain ⟨n, hn⟩ := hs
        refine ⟨n, ?_⟩
        have hx_val : (x_vec : Fin m → ℂ) = fun i ↦
            (∑ j : Fin d_r, ((c₁ j : ℕ) : ℂ) * v (idx j) i) -
              (∑ j : Fin d_r, ((c₂ j : ℕ) : ℂ) * v (idx j) i) := by
          funext i
          simp only [x_vec, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
            Rat.smul_def, coeff, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
        have hdiff : A_Γ x_vec s =
            (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (embed c₁ k : ℂ) * v k i) -
              (∑ i : Fin m, (a s i : ℂ) * ∑ k : Fin N, (embed c₂ k : ℂ) * v k i) := by
          simp_rw [hsum_embed]
          change ∑ i : Fin m, (a s i : ℂ) * (x_vec : Fin m → ℂ) i = _
          rw [hx_val]
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hdiff, hn]
        ring
      choose n hn using hcoord
      have hdecomp : A_Γ x_vec =
          ∑ s : Fin r, (n s : ℚ) • Pi.single s (2 * (Real.pi : ℂ) * Complex.I) := by
        funext s
        simp [hn s, Pi.single_apply, Rat.smul_def]
      rw [hdecomp]
      exact Submodule.sum_mem K_π fun s _ ↦
        Submodule.smul_mem K_π _ (Submodule.subset_span ⟨s, rfl⟩)
    have hψ_zero : ∑ j : Fin d_r, coeff j • w_q (idx j) = 0 := by
      have h1 : ψ x_vec = 0 := (Submodule.Quotient.mk_eq_zero K_π).mpr hAx_mem
      simpa only [x_vec, map_sum, map_smul, w_q] using h1
    have hzero := Fintype.linearIndependent_iff.mp hidx_li coeff hψ_zero
    funext j
    apply Fin.ext
    have hj : ((c₁ j : ℕ) : ℚ) = ((c₂ j : ℕ) : ℚ) := sub_eq_zero.mp (hzero j)
    exact_mod_cast hj
  have hcardU : U.card = S ^ d_r := by
    simp [U]
  exact hcardU ▸ hcard_le U hU_lt hU_inj

end PrivateHelpers

/-! ### Part 3: Emsalem's Hyperplane Theorem and Corollaries -/

/-- **Emsalem's hyperplane theorem (linear dependence form)**: for every $m \in \mathbb{N}$ and
every complex subspace $V \subseteq \mathbb{C}^m$ satisfying $V \cap \mathbb{Q}^m = \{0\}$ (in
particular, every complex hyperplane of codimension $1$ meeting $\mathbb{Q}^m$ only at $0$), any
$m(m - 1) + 1$ vectors in $V \cap \mathcal{L}^m$ are $\mathbb{Q}$-linearly dependent. -/
theorem emsalem_hyperplane_not_linearIndependent :
    ∀ {m : ℕ} {V : Submodule ℂ (Fin m → ℂ)},
      (∀ q : Fin m → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0) →
      ∀ {v : Fin (m * (m - 1) + 1) → Fin m → ℂ},
        (∀ k, v k ∈ V) →
        (∀ k i, v k i ∈ expAddChar.algebraicLogs) →
        ¬ LinearIndependent ℚ v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V hV_rat v hvV hv_log hv_li
    rcases m with _ | m'
    · exact hv_li.ne_zero (0 : Fin 1) (Subsingleton.elim _ _)
    · rcases m' with _ | m''
      · have hnot_top : V ≠ ⊤ := by
          intro htop
          have hmem : (fun _ : Fin 1 ↦ ((1 : ℚ) : ℂ)) ∈ V := by rw [htop]; trivial
          have h0 := congr_fun (hV_rat (fun _ ↦ 1) hmem) 0
          norm_num at h0
        have hlt : Module.finrank ℂ V < 1 := by
          have h1 := Submodule.finrank_lt hnot_top
          simpa using h1
        have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        exact hv_li.ne_zero (0 : Fin 1) (by simpa [hbot] using hvV 0)
      · let m : ℕ := m'' + 2
        have hm2 : 2 ≤ m := by omega
        have hnot_top : V ≠ ⊤ := by
          intro htop
          have hmem : (fun _ : Fin m ↦ ((1 : ℚ) : ℂ)) ∈ V := by rw [htop]; trivial
          have h0 := congr_fun (hV_rat (fun _ ↦ 1) hmem) ⟨0, by omega⟩
          norm_num at h0
        have hV_dim : Module.finrank ℂ V ≤ m - 1 := by
          have hlt := Submodule.finrank_lt hnot_top
          rw [Module.finrank_fin_fun] at hlt
          omega
        obtain ⟨L₀, hL₀⟩ :=
          exists_mvPolynomial_eval_exp_eq_zero_of_subspace hm2 V hV_dim v hvV
            (fun k i ↦ by
              simpa only [AddChar.mem_algebraicLogs, expAddChar_apply] using hv_log k i)
        set L : ℕ := max L₀ (m ^ m + 1)
        have hL_ge : L₀ ≤ L := le_max_left _ _
        have hL_pow : m ^ m + 1 ≤ L := le_max_right _ _
        obtain ⟨F₀, hF₀_ne, hF₀_deg, hF₀_van⟩ := hL₀ L hL_ge
        set S : ℕ := L ^ (2 * m ^ 2)
        set D : ℕ := m * L ^ (2 * m ^ 2 * (m - 1) + m)
        have hS1 : 1 ≤ S := one_le_pow₀ (by omega)
        obtain ⟨r, hr1, hrm, a, ha_li, hcard_le⟩ :=
          exists_linearIndependent_int_char_card_le_of_mvPolynomial_eval_exp_eq_zero
            (by omega : 1 ≤ m) hS1 v F₀ hF₀_ne hF₀_deg hF₀_van
        have hlt := pow_lt_pow_emsalem hm2 hrm hL_pow
        rcases eq_or_lt_of_le hrm with rfl | hrm_lt
        · have hle := emsalem_step_r_eq_m hV_rat hvV hv_li a ha_li hcard_le
          exact not_lt_of_ge hle hlt
        · have hle := emsalem_step_r_lt_m hm2 hr1 hrm_lt hS1 hV_rat hvV hv_log hv_li a ha_li
            (fun V' hV' v' hv'V hv'log ↦ ih (m - r) (by omega) hV' hv'V hv'log) hcard_le
          exact not_lt_of_ge hle hlt

/-- **Emsalem's hyperplane theorem (finiteness)**: for every $m \in \mathbb{N}$ and every complex
subspace $V \subseteq \mathbb{C}^m$ satisfying $V \cap \mathbb{Q}^m = \{0\}$, the
$\mathbb{Q}$-subspace $V \cap \mathcal{L}^m$ is finite-dimensional over $\mathbb{Q}$. -/
theorem emsalem_hyperplane_finite {m : ℕ} {V : Submodule ℂ (Fin m → ℂ)}
    (hV_rat : ∀ q : Fin m → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0) :
    Module.Finite ℚ (algebraicLogsInter V) :=
  (finite_and_finrank_le_of_not_linearIndependent fun f hf ↦
    emsalem_hyperplane_not_linearIndependent hV_rat
      (fun k ↦ (mem_algebraicLogsInter.mp (f k).2).1)
      (fun k ↦ (mem_algebraicLogsInter.mp (f k).2).2)
      (hf.map' (algebraicLogsInter V).subtype (Submodule.ker_subtype _))).1

/-- **Emsalem's hyperplane theorem (dimension bound)**: for every $m \in \mathbb{N}$ and every
complex subspace $V \subseteq \mathbb{C}^m$ satisfying $V \cap \mathbb{Q}^m = \{0\}$ (in
particular, every complex hyperplane of codimension $1$ meeting $\mathbb{Q}^m$ only at $0$), the
$\mathbb{Q}$-subspace $V \cap \mathcal{L}^m$ obeys
$$\dim_{\mathbb{Q}}(V \cap \mathcal{L}^m) \le m(m - 1).$$ -/
theorem emsalem_hyperplane_finrank_le {m : ℕ} {V : Submodule ℂ (Fin m → ℂ)}
    (hV_rat : ∀ q : Fin m → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0) :
    Module.finrank ℚ (algebraicLogsInter V) ≤ m * (m - 1) :=
  (finite_and_finrank_le_of_not_linearIndependent fun f hf ↦
    emsalem_hyperplane_not_linearIndependent hV_rat
      (fun k ↦ (mem_algebraicLogsInter.mp (f k).2).1)
      (fun k ↦ (mem_algebraicLogsInter.mp (f k).2).2)
      (hf.map' (algebraicLogsInter V).subtype (Submodule.ker_subtype _))).2

/-- **Kernel formulation of Emsalem's hyperplane theorem**: if $\varphi : \mathbb{C}^m \to
\mathbb{C}$ is a $\mathbb{C}$-linear functional vanishing on no nonzero vector of $\mathbb{Q}^m$,
then $\ker \varphi \cap \mathcal{L}^m$ is finite-dimensional over $\mathbb{Q}$ with
$\dim_{\mathbb{Q}}(\ker \varphi \cap \mathcal{L}^m) \le m(m - 1)$. -/
theorem emsalem_ker_finrank_le {m : ℕ} (φ : (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ q : Fin m → ℚ, φ (fun i ↦ (q i : ℂ)) = 0 → q = 0) :
    Module.Finite ℚ (algebraicLogsInter (LinearMap.ker φ)) ∧
      Module.finrank ℚ (algebraicLogsInter (LinearMap.ker φ)) ≤ m * (m - 1) :=
  ⟨emsalem_hyperplane_finite fun q hq ↦ hφ q (LinearMap.mem_ker.mp hq),
    emsalem_hyperplane_finrank_le fun q hq ↦ hφ q (LinearMap.mem_ker.mp hq)⟩

/-- **Linear-form formulation of Emsalem's hyperplane theorem**: if $\beta_1, \dots, \beta_m \in
\mathbb{C}$ are $\mathbb{Q}$-linearly independent, then the hyperplane
$V_\beta = \{z \in \mathbb{C}^m : \sum_{i=1}^m \beta_i z_i = 0\}$ satisfies
$\dim_{\mathbb{Q}}(V_\beta \cap \mathcal{L}^m) \le m(m - 1)$ and $V_\beta \cap \mathcal{L}^m$ is
finite-dimensional over $\mathbb{Q}$. -/
theorem emsalem_linearForm_finrank_le {m : ℕ} {β : Fin m → ℂ}
    (hβ : LinearIndependent ℚ β) :
    let φ : (Fin m → ℂ) →ₗ[ℂ] ℂ := ∑ i : Fin m, β i • LinearMap.proj i
    Module.Finite ℚ (algebraicLogsInter (LinearMap.ker φ)) ∧
      Module.finrank ℚ (algebraicLogsInter (LinearMap.ker φ)) ≤ m * (m - 1) := by
  refine emsalem_ker_finrank_le (∑ i : Fin m, β i • LinearMap.proj i) fun q hq ↦ ?_
  have hsum : ∑ i : Fin m, q i • β i = 0 := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at hq
    simpa only [Rat.smul_def, mul_comm] using hq
  exact funext (Fintype.linearIndependent_iff.mp hβ q hsum)

/-! ### Part 4: Low-Dimensional Base Cases and Rational-Hyperplane Sharpness -/

/-- **Base case $m = 1$**: every codimension-$1$ complex subspace $V \subseteq \mathbb{C}^1$
satisfies $V = \{0\}$ and $\dim_{\mathbb{Q}}(V \cap \mathcal{L}) = 0 = 1 \cdot (1 - 1)$. -/
theorem emsalem_finrank_eq_zero_of_one {V : Submodule ℂ (Fin 1 → ℂ)}
    (hV : Module.finrank ℂ V = 0) :
    V = ⊥ ∧ Module.finrank ℚ (algebraicLogsInter V) = 0 := by
  have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hV
  refine ⟨hbot, ?_⟩
  have hrat : ∀ q : Fin 1 → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0 := by
    intro q hq
    rw [hbot, Submodule.mem_bot] at hq
    funext i
    have hi : (q i : ℂ) = 0 := congr_fun hq i
    exact_mod_cast hi
  exact Nat.eq_zero_of_le_zero (emsalem_hyperplane_finrank_le hrat)

/-- **Base case $m = 2$**: every complex subspace $V \subseteq \mathbb{C}^2$ with
$V \cap \mathbb{Q}^2 = \{0\}$ has $V \cap \mathcal{L}^2$ finite-dimensional over $\mathbb{Q}$ of
dimension at most $2 = 2 \cdot (2 - 1)$. -/
theorem emsalem_finrank_le_two_of_two {V : Submodule ℂ (Fin 2 → ℂ)}
    (hV_rat : ∀ q : Fin 2 → ℚ, (fun i ↦ (q i : ℂ)) ∈ V → q = 0) :
    Module.Finite ℚ (algebraicLogsInter V) ∧ Module.finrank ℚ (algebraicLogsInter V) ≤ 2 :=
  ⟨emsalem_hyperplane_finite hV_rat, emsalem_hyperplane_finrank_le hV_rat⟩

/-- **Sharpness of the irrationality hypothesis $V \cap \mathbb{Q}^m = \{0\}$**:
the rational hyperplane $V_{\mathrm{rat}} = \{(z_1, z_2) \in \mathbb{C}^2 : z_1 - z_2 = 0\}$ has
codimension $1$ in $\mathbb{C}^2$, contains the nonzero rational vector $(1, 1)$, admits an
infinite $\mathbb{Q}$-linearly independent family $\{(\log p, \log p) : p \text{ prime}\}$ inside
$V_{\mathrm{rat}} \cap \mathcal{L}^2$, and therefore fails to be finite-dimensional over
$\mathbb{Q}$; moreover $(1, 1) \in V_{\mathrm{rat}} \setminus (V_{\mathrm{rat}} \cap
\mathcal{L}^2)$ witnesses non-tautology of `Complex.algebraicLogsInter`. -/
theorem emsalem_rational_hyperplane_sharpness :
    let φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2) -
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (1 : Fin 2)
    let V_rat : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker φ
    Module.finrank ℂ V_rat = 1 ∧
      (fun _ : Fin 2 ↦ ((1 : ℚ) : ℂ)) ∈ V_rat ∧
      (fun _ : Fin 2 ↦ (1 : ℚ)) ≠ 0 ∧
      (fun _ : Fin 2 ↦ (1 : ℂ)) ∉ algebraicLogsInter V_rat ∧
      (∃ f : {p : ℕ // p.Prime} → algebraicLogsInter V_rat,
        (∀ p, (f p : Fin 2 → ℂ) = fun _ ↦ (Real.log (p.1 : ℝ) : ℂ)) ∧
        LinearIndependent ℚ f) ∧
      ¬ Module.Finite ℚ (algebraicLogsInter V_rat) := by
  intro φ V_rat
  have hφ_surj : Function.Surjective φ := fun c ↦
    ⟨![c, 0], by simp [φ]⟩
  have hdim : Module.finrank ℂ V_rat = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    dsimp only [V_rat]
    omega
  have h1_mem : (fun _ : Fin 2 ↦ ((1 : ℚ) : ℂ)) ∈ V_rat := by
    simp [V_rat, φ]
  have h1_ne : (fun _ : Fin 2 ↦ (1 : ℚ)) ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  have h1_not_log : (fun _ : Fin 2 ↦ (1 : ℂ)) ∉ algebraicLogsInter V_rat := by
    intro hmem
    have h0 : IsAlgebraic ℚ (Complex.exp ((1 : ℚ) : ℂ)) := by
      simpa [mem_algebraicLogsInter_iff_isAlgebraic] using
        (mem_algebraicLogsInter_iff_isAlgebraic.mp hmem).2 0
    exact Complex.transcendental_rat_exp_ratCast one_ne_zero h0
  let f : {p : ℕ // p.Prime} → algebraicLogsInter V_rat := fun p ↦
    ⟨fun _ ↦ (Real.log (p.1 : ℝ) : ℂ), by
      rw [mem_algebraicLogsInter_iff_isAlgebraic]
      refine ⟨by simp [V_rat, φ], fun _ ↦ ?_⟩
      rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr p.2.pos), Complex.ofReal_natCast]
      exact isAlgebraic_natCast p.1⟩
  have hf_li : LinearIndependent ℚ f := by
    have hreal : LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ Real.log (p.1 : ℝ)) :=
      Real.linearIndependent_rat_log_of_prime (fun p ↦ p.2) Subtype.val_injective
    have hC :
        LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ (Real.log (p.1 : ℝ) : ℂ)) :=
      hreal.map' ((Algebra.linearMap ℝ ℂ).restrictScalars ℚ)
        (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
    let p0 : (Fin 2 → ℂ) →ₗ[ℚ] ℂ :=
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).restrictScalars ℚ
    have hproj : p0.comp (algebraicLogsInter V_rat).subtype ∘ f =
        fun p : {p : ℕ // p.Prime} ↦ (Real.log (p.1 : ℝ) : ℂ) := rfl
    exact LinearIndependent.of_comp (p0.comp (algebraicLogsInter V_rat).subtype)
      (by rwa [hproj])
  have hnot_fin : ¬ Module.Finite ℚ (algebraicLogsInter V_rat) := by
    intro hfin
    have hinf : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
    let n := Module.finrank ℚ (algebraicLogsInter V_rat)
    let e : Fin (n + 1) ↪ {p : ℕ // p.Prime} :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    have hcard : n + 1 ≤ n := by
      simpa [n] using (hf_li.comp e e.injective).fintype_card_le_finrank
    omega
  exact ⟨hdim, h1_mem, h1_ne, h1_not_log, ⟨f, fun _ ↦ rfl, hf_li⟩, hnot_fin⟩

end Complex
