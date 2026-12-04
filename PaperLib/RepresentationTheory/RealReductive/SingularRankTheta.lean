module

public import Mathlib

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

/-!
# Singular-Rank Criterion for Unitary Theta Lifts on Hermitian Cones

This module formalizes the singular-rank theory of global automorphic theta lifts from
compact unitary groups $U(m)$ to quasi-split unitary groups $U(r, r)$ along the Siegel
parabolic unipotent radical in the strict low-rank regime $2 \le m < r$.

## Mathematical overview

1. **Factorized Hermitian moment forms and determinantal vanishing** (`hermMoment`,
   `IsNonsingHerm`, `IsSingHerm`, `hermCorank`, `rank_eq_of_isUnit_det`,
   `rank_hermMoment_eq_frame`, `det_hermMoment_eq_zero`):
   Over $\mathbb{C}$, nonsingular $r \times r$ Hermitian matrices satisfy $\mathrm{rank}(T) = r$
   and corank $0$. For every frame $X \in M_{m \times r}(\mathbb{C})$ and inner matrix
   $H \in M_{m \times m}(\mathbb{C})$, the Hermitian moment form $X^* H X$ has rank at most $m$,
   and exact rank $\mathrm{rank}(X)$ whenever $H$ is positive-definite. Consequently, for
   $2 \le m < r$, every moment matrix $X^* H X$ has corank defect $\ge r - m \ge 1$ and
   vanishing determinant $\det(X^* H X) = 0$.
2. **Spectral moment-cone characterization and $\mathrm{GL}_r(\mathbb{C})$ congruence**
   (`leviCongr`, `embedFrame`, `stratumFrame`, `blockPadHerm`, `howeStratumSet`, `singConeSet`,
   `mem_singConeSet_iff_moment`):
   The image of the positive-semidefinite Hermitian moment map $(X, H) \mapsto X^* H X$ coincides
   with the singular positive-semidefinite cone $\{T \in \mathrm{Her}_r^+(\mathbb{C}) :
   \mathrm{rank}(T) \le m\}$, decomposing into $m + 1$ pairwise disjoint $\mathrm{GL}_r(\mathbb{C})$
   congruence strata indexed by $\mathrm{Fin}(m + 1)$ of cardinality $m + 1 \ge 3$.
3. **Global unitary theta lifts and Rallis-Li vanishing** (`SiegelFourierFamily`,
   `ThetaLiftPacket`, `IsHoweSingular`, `AttainsMaxRank`, `IsAdmissibleTheta`,
   `rallis_li_highRank_vanish`, `rallis_li_nonsing_vanish`):
   Howe singular rank $\le m$ is equivalent to identical vanishing of all Fourier coefficients of
   rank $> m$ and equivalent to finite decomposition over the $m + 1$ singular rank strata. For
   $2 \le m < r$, all nonsingular Whittaker-Fourier coefficients ($\det T \ne 0$) and all modes of
   rank $k$ with $m < k \le r$ vanish identically, while maximal singular rank $k = m$ is attained
   on block-embedded positive-definite frames $X_0 = [I_m \mid 0]$.
4. **Sharpness and explicit low-rank realizations** (`sharp_eqRank_moment`, `sharp_eqRank_theta`,
   `sharp_intermed_vanish`, `packetCorankOne`, `packetCorankTwo`):
   Sharpness theorems establish failure of automatic determinantal vanishing at $m = r \ge 2$,
   nonvanishing of rank-$m$ block modes despite $\det T = 0$, and identical vanishing at
   intermediate singular rank $m + 1$ when $m + 1 < r$, with closed realizations at $(2, 3)$ and
   $(3, 5)$.

## References

- R. Howe (1982), *On a notion of rank for unitary representations of the classical groups*, in
  Harmonic Analysis and Group Representations, C.I.M.E. II Ciclo 1980, Liguori, 223-331, Thm. 1.1.
- J.-S. Li (1989), *Singular unitary representations of classical groups*, Invent. Math. 97,
  237-255, Thm. 2.1 and Sec. 5.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.SingularRankTheta

open scoped Matrix BigOperators ComplexOrder

/-! ### Hermitian Moment Forms, Corank Defect, and Determinantal Vanishing -/

/-- Factorized Hermitian oscillator moment matrix $X^* H X \in M_{r \times r}(\mathbb{C})$. -/
noncomputable def hermMoment {m r : ℕ}
    (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  X.conjTranspose * H * X

@[scoped simp] theorem hermMoment_zero_left {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    hermMoment (0 : Matrix (Fin m) (Fin r) ℂ) H = 0 := by simp [hermMoment]

@[scoped simp] theorem hermMoment_zero_right {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ) :
    hermMoment X (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by simp [hermMoment]

@[scoped simp] theorem hermMoment_one_left {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    hermMoment (1 : Matrix (Fin r) (Fin r) ℂ) H = H := by simp [hermMoment]

/-- Right covariance $g^* (X^* H X) g = (X g)^* H (X g)$ of `hermMoment`. -/
theorem hermMoment_mul_right {m r s : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) (g : Matrix (Fin r) (Fin s) ℂ) :
    g.conjTranspose * hermMoment X H * g = hermMoment (X * g) H := by
  simp only [hermMoment, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- If $H$ is Hermitian, then $X^* H X$ is Hermitian for every frame $X$. -/
theorem isHermitian_hermMoment {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) : (hermMoment X H).IsHermitian := by
  rw [Matrix.IsHermitian, hermMoment, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- If $H$ is positive-semidefinite, then $X^* H X$ is positive-semidefinite. -/
theorem posSemidef_hermMoment {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) : (hermMoment X H).PosSemidef :=
  hH.conjTranspose_mul_mul_same X

/-- If $H \in M_{r \times r}(\mathbb{C})$ is positive-definite and $\det X$ is a unit, then
$X^* H X$ is positive-definite. -/
theorem posDef_hermMoment_unit {r : ℕ} {X H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.PosDef) (hX : IsUnit X.det) : (hermMoment X H).PosDef :=
  hH.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det X).mpr hX))

/-- The matrix rank of $X^* H X$ is bounded above by the frame rank $\mathrm{rank}(X)$. -/
theorem rank_hermMoment_le_frame {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) : (hermMoment X H).rank ≤ X.rank :=
  Matrix.rank_mul_le_right (X.conjTranspose * H) X

/-- The matrix rank of $X^* H X$ is bounded above by the Gram rank $\mathrm{rank}(H)$. -/
theorem rank_hermMoment_le_gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) : (hermMoment X H).rank ≤ H.rank :=
  (Matrix.rank_mul_le_left (X.conjTranspose * H) X).trans
    (Matrix.rank_mul_le_right X.conjTranspose H)

/-- The matrix rank of $X^* H X \in M_{r \times r}(\mathbb{C})$ never exceeds $m$. -/
theorem rank_hermMoment_le_dim {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    (H : Matrix (Fin m) (Fin m) ℂ) : (hermMoment X H).rank ≤ m :=
  (rank_hermMoment_le_frame X H).trans
    ((Matrix.rank_le_card_height X).trans (Fintype.card_fin m).le)

/-- When $H \in M_{m \times m}(\mathbb{C})$ is positive-definite, $X^* H X$ and $X$ have identical
nullspaces and hence equal rank $\mathrm{rank}(X^* H X) = \mathrm{rank}(X)$ for every rectangular
frame $X \in M_{m \times r}(\mathbb{C})$. -/
theorem rank_hermMoment_eq_frame {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef) : (hermMoment X H).rank = X.rank := by
  have hKerEq : LinearMap.ker (hermMoment X H).mulVecLin = LinearMap.ker X.mulVecLin := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      by_contra hXv
      have hPos : 0 < RCLike.re (star (X *ᵥ v) ⬝ᵥ (H *ᵥ (X *ᵥ v))) := hH.re_dotProduct_pos hXv
      have hQuad : star (X *ᵥ v) ⬝ᵥ (H *ᵥ (X *ᵥ v)) = 0 := by
        calc
          star (X *ᵥ v) ⬝ᵥ (H *ᵥ (X *ᵥ v))
              = (star v ᵥ* X.conjTranspose) ⬝ᵥ (H *ᵥ (X *ᵥ v)) := by rw [Matrix.star_mulVec]
          _ = star v ⬝ᵥ (X.conjTranspose *ᵥ (H *ᵥ (X *ᵥ v))) :=
                (Matrix.dotProduct_mulVec (star v) X.conjTranspose (H *ᵥ (X *ᵥ v))).symm
          _ = star v ⬝ᵥ ((hermMoment X H) *ᵥ v) := by
                simp only [hermMoment, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hv, dotProduct_zero]
      rw [hQuad, map_zero] at hPos
      exact lt_irrefl 0 hPos
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      simp only [hermMoment, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hRN₁ := LinearMap.finrank_range_add_finrank_ker (hermMoment X H).mulVecLin
  have hRN₂ := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [hKerEq] at hRN₁
  change Module.finrank ℂ (LinearMap.range (hermMoment X H).mulVecLin) =
    Module.finrank ℂ (LinearMap.range X.mulVecLin)
  omega

/-- Predicate for nonsingular $r \times r$ Hermitian Fourier modes ($T^* = T$ and
$\det T \in \mathbb{C}^\times$). -/
def IsNonsingHerm {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  T.IsHermitian ∧ IsUnit T.det

/-- Predicate for singular $r \times r$ Hermitian Fourier modes ($T^* = T$ and $\det T = 0$). -/
def IsSingHerm {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  T.IsHermitian ∧ T.det = 0

/-- Ambient corank defect $r - \mathrm{rank}(T)$ of an $r \times r$ complex matrix. -/
noncomputable def hermCorank {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) : ℕ :=
  r - T.rank

private lemma rank_le_ambient {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) : T.rank ≤ r := by
  simpa using Matrix.rank_le_card_width T

/-- Exact rank-corank conservation $\mathrm{rank}(T) + \mathrm{corank}(T) = r$. -/
theorem rank_add_hermCorank {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    T.rank + hermCorank T = r := by
  have hle : T.rank ≤ r := rank_le_ambient T
  unfold hermCorank
  omega

/-- Every $r \times r$ matrix over $\mathbb{C}$ with invertible determinant has full rank $r$. -/
theorem rank_eq_of_isUnit_det {r : ℕ} {T : Matrix (Fin r) (Fin r) ℂ} (hT : IsUnit T.det) :
    T.rank = r := by
  simpa using Matrix.rank_of_isUnit T ((Matrix.isUnit_iff_isUnit_det T).mpr hT)

/-- Over $\mathbb{C}$, an $r \times r$ matrix has invertible determinant iff its rank equals $r$. -/
theorem isUnit_det_iff_rank_eq {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    IsUnit T.det ↔ T.rank = r := by
  refine ⟨rank_eq_of_isUnit_det, fun hRank ↦ ?_⟩
  have hRN := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  have hDom : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  have hRange : Module.finrank ℂ (LinearMap.range T.mulVecLin) = r := hRank
  have hKerZero : Module.finrank ℂ (LinearMap.ker T.mulVecLin) = 0 := by omega
  have hInj : Function.Injective T.mulVec :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hKerZero)
  exact (Matrix.isUnit_iff_isUnit_det T).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)

/-- Over $\mathbb{C}$, $\det T = 0$ if and only if $\mathrm{rank}(T) < r$. -/
theorem det_eq_zero_iff_rank_lt {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    T.det = 0 ↔ T.rank < r := by
  have hle : T.rank ≤ r := rank_le_ambient T
  have hUnit := isUnit_det_iff_rank_eq T
  rw [isUnit_iff_ne_zero] at hUnit
  refine ⟨fun hZero ↦ ?_, fun hLt ↦ ?_⟩
  · have hNeRk : T.rank ≠ r := fun hEq ↦ hUnit.mpr hEq hZero
    omega
  · by_contra hNe
    have hEq : T.rank = r := hUnit.mp hNe
    omega

/-- Over $\mathbb{C}$, $\det T = 0$ if and only if $1 \le \mathrm{corank}(T)$. -/
theorem det_eq_zero_iff_corank {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    T.det = 0 ↔ 1 ≤ hermCorank T := by
  have hle : T.rank ≤ r := rank_le_ambient T
  rw [det_eq_zero_iff_rank_lt]
  unfold hermCorank
  omega

theorem isNonsingHerm_iff_det_ne {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    IsNonsingHerm T ↔ T.IsHermitian ∧ T.det ≠ 0 := by
  simp [IsNonsingHerm, isUnit_iff_ne_zero]

theorem isNonsingHerm_iff_rank {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    IsNonsingHerm T ↔ T.IsHermitian ∧ T.rank = r := by
  rw [IsNonsingHerm, isUnit_det_iff_rank_eq]

theorem isSingHerm_iff_corank {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    IsSingHerm T ↔ T.IsHermitian ∧ 1 ≤ hermCorank T := by
  rw [IsSingHerm, det_eq_zero_iff_corank]

/-- No $r \times r$ matrix is simultaneously singular Hermitian and nonsingular Hermitian. -/
theorem not_sing_and_nonsing {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    ¬ (IsSingHerm T ∧ IsNonsingHerm T) :=
  fun ⟨⟨_, hZero⟩, ⟨_, hUnit⟩⟩ ↦ hUnit.ne_zero hZero

/-- When $m \le r$, every factorized Hermitian moment $X^* H X$ has corank at least $r - m$. -/
theorem corank_hermMoment_ge {m r : ℕ} (hle : m ≤ r)
    (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) :
    r - m ≤ hermCorank (hermMoment X H) := by
  have hrk : (hermMoment X H).rank ≤ m := rank_hermMoment_le_dim X H
  unfold hermCorank
  omega

/-- In the strict low-rank regime $2 \le m < r$, we have $3 \le r$, $1 \le r - m$, and the rank gap
$r - m$ bounds below the corank of every moment matrix $X^* H X$. -/
theorem corank_hermMoment_pos {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) :
    3 ≤ r ∧ m ≤ r ∧ 1 ≤ r - m ∧ r - m ≤ hermCorank (hermMoment X H) :=
  ⟨by omega, Nat.le_of_lt hmr, by omega, corank_hermMoment_ge (Nat.le_of_lt hmr) X H⟩

/-- Determinantal vanishing in the low-rank regime $2 \le m < r$: $\det(X^* H X) = 0$. -/
theorem det_hermMoment_eq_zero {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) :
    (hermMoment X H).det = 0 := by
  have hcor := corank_hermMoment_pos hm hmr X H
  rw [det_eq_zero_iff_corank]
  omega

/-- Non-invertibility of $\det(X^* H X)$ in the strict low-rank regime $2 \le m < r$. -/
theorem not_isUnit_det_hermMoment {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) :
    ¬ IsUnit (hermMoment X H).det := by
  rw [isUnit_iff_ne_zero, not_not]
  exact det_hermMoment_eq_zero hm hmr X H

/-- No factorized moment matrix $X^* H X$ can be nonsingular Hermitian when $2 \le m < r$. -/
theorem not_isNonsing_hermMoment {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ) :
    ¬ IsNonsingHerm (hermMoment X H) :=
  fun hN ↦ not_isUnit_det_hermMoment hm hmr X H hN.2

/-- Every Hermitian inner form $H$ induces a singular Hermitian moment $X^* H X$ when
$2 \le m < r$. -/
theorem isSingHerm_hermMoment {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    (X : Matrix (Fin m) (Fin r) ℂ) {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) :
    IsSingHerm (hermMoment X H) :=
  ⟨isHermitian_hermMoment X hH, det_hermMoment_eq_zero hm hmr X H⟩

/-! ### Levi Congruence Invariance and Block-Embedded Singular Frames -/

/-- Siegel Levi congruence action $(g, T) \mapsto g^* T g$ on $r \times r$ complex matrices. -/
noncomputable def leviCongr {r : ℕ} (g T : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  g.conjTranspose * T * g

@[scoped simp] theorem leviCongr_one {r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    leviCongr (1 : Matrix (Fin r) (Fin r) ℂ) T = T := by simp [leviCongr]

@[scoped simp] theorem leviCongr_zero {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ) :
    leviCongr g (0 : Matrix (Fin r) (Fin r) ℂ) = 0 := by simp [leviCongr]

/-- Contravariant composition law $(g_1 g_2)^* T (g_1 g_2) = g_2^* (g_1^* T g_1) g_2$. -/
theorem leviCongr_mul {r : ℕ} (g₁ g₂ T : Matrix (Fin r) (Fin r) ℂ) :
    leviCongr (g₁ * g₂) T = leviCongr g₂ (leviCongr g₁ T) := by
  simp only [leviCongr, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Levi congruence preserves Hermiticity. -/
theorem isHermitian_leviCongr {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : T.IsHermitian) : (leviCongr g T).IsHermitian :=
  isHermitian_hermMoment g hT

/-- Levi congruence preserves positive-semidefiniteness. -/
theorem posSemidef_leviCongr {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : T.PosSemidef) : (leviCongr g T).PosSemidef :=
  posSemidef_hermMoment g hT

/-- Right congruence by any matrix $g$ cannot increase rank. -/
theorem rank_leviCongr_le {r : ℕ} (g T : Matrix (Fin r) (Fin r) ℂ) :
    (leviCongr g T).rank ≤ T.rank :=
  rank_hermMoment_le_gram g T

/-- Invertible Levi congruence $g \in \mathrm{GL}_r(\mathbb{C})$ preserves exact matrix rank. -/
theorem rank_leviCongr_eq {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : IsUnit g.det) (T : Matrix (Fin r) (Fin r) ℂ) : (leviCongr g T).rank = T.rank := by
  apply le_antisymm (rank_leviCongr_le g T)
  have hRecover : leviCongr g⁻¹ (leviCongr g T) = T := by
    rw [← leviCongr_mul, Matrix.mul_nonsing_inv g hg, leviCongr_one]
  calc
    T.rank = (leviCongr g⁻¹ (leviCongr g T)).rank := by rw [hRecover]
    _ ≤ (leviCongr g T).rank := rank_leviCongr_le g⁻¹ (leviCongr g T)

/-- Invertible Levi congruence preserves ambient corank defect. -/
theorem corank_leviCongr_eq {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : IsUnit g.det) (T : Matrix (Fin r) (Fin r) ℂ) :
    hermCorank (leviCongr g T) = hermCorank T := by
  simp only [hermCorank, rank_leviCongr_eq hg T]

theorem isNonsing_leviCongr_iff {r : ℕ} {g T : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnit g.det) :
    IsNonsingHerm (leviCongr g T) ↔ IsNonsingHerm T := by
  have hRec : leviCongr g⁻¹ (leviCongr g T) = T := by
    rw [← leviCongr_mul, Matrix.mul_nonsing_inv g hg, leviCongr_one]
  rw [isNonsingHerm_iff_rank, isNonsingHerm_iff_rank, rank_leviCongr_eq hg T]
  exact ⟨fun h ↦ ⟨hRec ▸ isHermitian_leviCongr g⁻¹ h.1, h.2⟩,
    fun h ↦ ⟨isHermitian_leviCongr g h.1, h.2⟩⟩

theorem isSing_leviCongr_iff {r : ℕ} {g T : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnit g.det) :
    IsSingHerm (leviCongr g T) ↔ IsSingHerm T := by
  have hRec : leviCongr g⁻¹ (leviCongr g T) = T := by
    rw [← leviCongr_mul, Matrix.mul_nonsing_inv g hg, leviCongr_one]
  rw [isSingHerm_iff_corank, isSingHerm_iff_corank, corank_leviCongr_eq hg T]
  exact ⟨fun h ↦ ⟨hRec ▸ isHermitian_leviCongr g⁻¹ h.1, h.2⟩,
    fun h ↦ ⟨isHermitian_leviCongr g h.1, h.2⟩⟩

/-- Canonical partial-isometric frame $X_0 = [I_m \mid 0] \in M_{m \times r}(\mathbb{C})$. -/
def embedFrame (m r : ℕ) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Truncated stratum frame $X_k \in M_{m \times r}(\mathbb{C})$ activating the first $k$ coordinate
rows for $k \in \mathrm{Fin}(m + 1)$. -/
def stratumFrame (m r : ℕ) (k : Fin (m + 1)) : Matrix (Fin m) (Fin r) ℂ :=
  Matrix.of fun i j ↦ if i.val < k.val ∧ i.val = j.val then 1 else 0

/-- Block-padded $r \times r$ matrix $\mathrm{diag}(H, 0_{r - m})$ extending
$H \in M_{m \times m}(\mathbb{C})$ by zeros on the complementary $r - m$ coordinates. -/
def blockPadHerm {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < m then
      if hj : j.val < m then H ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

@[scoped simp] theorem stratumFrame_zero (m r : ℕ) : stratumFrame m r 0 = 0 := by
  ext i j
  simp [stratumFrame]

/-- At the top stratum $k = m$ (`Fin.last m`), `stratumFrame` equals `embedFrame`. -/
theorem stratumFrame_last_eq (m r : ℕ) : stratumFrame m r (Fin.last m) = embedFrame m r := by
  ext i j
  simp [stratumFrame, embedFrame]

/-- Right-orthogonality of `stratumFrame`: when $m \le r$, $X_k X_k^*$ is the diagonal coordinate
projector onto the first $k$ coordinates of $\mathbb{C}^m$. -/
theorem stratumFrame_mul_conj {m r : ℕ} (hle : m ≤ r) (k : Fin (m + 1)) :
    stratumFrame m r k * (stratumFrame m r k).conjTranspose =
      Matrix.diagonal (fun i : Fin m ↦ if i.val < k.val then (1 : ℂ) else 0) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hak : a.val < k.val
    · have har : a.val < r := lt_of_lt_of_le a.isLt hle
      simp only [hak, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨a.val, har⟩]
      · simp [stratumFrame, hak]
      · intro j _ hj
        have hval : a.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp [stratumFrame, hval]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · simp only [hak, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [stratumFrame, hak]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases haj : a.val = j.val
    · have hbj : b.val ≠ j.val := fun h ↦ hab (Fin.ext (haj.trans h.symm))
      simp [stratumFrame, hbj]
    · simp [stratumFrame, haj]

/-- When $m \le r$, `embedFrame m r` satisfies $X_0 X_0^* = I_m$. -/
theorem embedFrame_mul_conj {m r : ℕ} (hle : m ≤ r) :
    embedFrame m r * (embedFrame m r).conjTranspose = 1 := by
  rw [← stratumFrame_last_eq, stratumFrame_mul_conj hle (Fin.last m)]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Exact rank of `stratumFrame`: when $m \le r$, $\mathrm{rank}(X_k) = k$ for every
$k \in \mathrm{Fin}(m + 1)$. -/
theorem rank_stratumFrame {m r : ℕ} (hle : m ≤ r) (k : Fin (m + 1)) :
    (stratumFrame m r k).rank = k.val := by
  classical
  have hRk : ((stratumFrame m r k) * (stratumFrame m r k).conjTranspose).rank =
      (stratumFrame m r k).rank := by
    calc
      ((stratumFrame m r k) * (stratumFrame m r k).conjTranspose).rank
          = ((stratumFrame m r k).conjTranspose.conjTranspose *
              (stratumFrame m r k).conjTranspose).rank := by rw [Matrix.conjTranspose_conjTranspose]
      _ = (stratumFrame m r k).conjTranspose.rank :=
            Matrix.rank_conjTranspose_mul_self (stratumFrame m r k).conjTranspose
      _ = (stratumFrame m r k).rank := Matrix.rank_conjTranspose (stratumFrame m r k)
  rw [← hRk, stratumFrame_mul_conj hle k, Matrix.rank_diagonal]
  let e : { i : Fin m // (if i.val < k.val then (1 : ℂ) else 0) ≠ 0 } ≃ Fin k.val :=
    { toFun := fun s ↦ ⟨s.1.val, by
        by_contra hnk
        exact s.2 (by simp [hnk])⟩
      invFun := fun j ↦
        ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩, by simp [j.isLt]⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Exact rank $m$ of `embedFrame m r` whenever $m \le r$. -/
theorem rank_embedFrame {m r : ℕ} (hle : m ≤ r) : (embedFrame m r).rank = m := by
  rw [← stratumFrame_last_eq]
  exact rank_stratumFrame hle (Fin.last m)

/-- Block-moment identity: $X_0^* H X_0 = \mathrm{diag}(H, 0_{r - m})$. -/
theorem hermMoment_embedFrame {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    hermMoment (embedFrame m r) H = blockPadHerm H := by
  ext i j
  simp only [hermMoment, Matrix.mul_apply, Matrix.conjTranspose_apply, embedFrame,
    Matrix.of_apply, blockPadHerm]
  by_cases hi : i.val < m
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val, hj⟩]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp
        · intro a _ ha
          have hne : a.val ≠ i.val := fun h ↦ ha (Fin.ext h)
          simp [hne]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · intro b _ hb
        have hne : b.val ≠ j.val := fun h ↦ hb (Fin.ext h)
        simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b.val ≠ j.val := Nat.ne_of_lt (lt_of_lt_of_le b.isLt (Nat.le_of_not_lt hj))
      simp [hne]
  · simp only [hi, ↓reduceDIte]
    have hge : m ≤ i.val := Nat.le_of_not_lt hi
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    suffices hInner : (∑ a : Fin m, star (if a.val = i.val then (1 : ℂ) else 0) *
        H a b) = 0 by rw [hInner, zero_mul]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : a.val ≠ i.val := Nat.ne_of_lt (lt_of_lt_of_le a.isLt hge)
    simp [hne]

/-- Hermiticity of `blockPadHerm H` when $H$ is Hermitian. -/
theorem isHermitian_blockPad {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) :
    (blockPadHerm (r := r) H).IsHermitian := by
  rw [← hermMoment_embedFrame H]
  exact isHermitian_hermMoment (embedFrame m r) hH

/-- Positive-semidefiniteness of `blockPadHerm H` when $H$ is positive-semidefinite. -/
theorem posSemidef_blockPad {m r : ℕ} {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosSemidef) :
    (blockPadHerm (r := r) H).PosSemidef := by
  rw [← hermMoment_embedFrame H]
  exact posSemidef_hermMoment (embedFrame m r) hH

/-- Exact rank $m$ of `blockPadHerm H` when $m \le r$ and $H$ is positive-definite. -/
theorem rank_blockPad_posDef {m r : ℕ} (hle : m ≤ r)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef) :
    (blockPadHerm (r := r) H).rank = m := by
  rw [← hermMoment_embedFrame H, rank_hermMoment_eq_frame (embedFrame m r) hH]
  exact rank_embedFrame hle

/-! ### Howe Rank Stratification and Spectral Moment-Cone Characterization -/

/-- Individual Howe singular rank-$k$ positive-semidefinite stratum in $M_{r \times r}(\mathbb{C})$
for $k \in \mathrm{Fin}(m + 1)$. -/
def howeStratumSet (m r : ℕ) (k : Fin (m + 1)) : Set (Matrix (Fin r) (Fin r) ℂ) :=
  {T | T.PosSemidef ∧ T.rank = k.val}

/-- Closed singular positive-semidefinite Hermitian cone of rank at most $m$ in
$M_{r \times r}(\mathbb{C})$. -/
def singConeSet (m r : ℕ) : Set (Matrix (Fin r) (Fin r) ℂ) :=
  {T | T.PosSemidef ∧ T.rank ≤ m}

/-- Finite cardinality of $\mathrm{Fin}(m + 1)$: when $2 \le m$, there are $m + 1 \ge 3$ strata. -/
theorem card_howeStrata {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (Fin (m + 1)) = m + 1 ∧ 3 ≤ Nat.card (Fin (m + 1)) := by
  rw [Nat.card_fin]
  exact ⟨rfl, by omega⟩

/-- Distinct Howe rank strata in $\mathrm{Fin}(m + 1)$ are pairwise disjoint. -/
theorem disjoint_howeStratumSet {m r : ℕ} {j k : Fin (m + 1)} (hjk : j ≠ k) :
    Disjoint (howeStratumSet m r j) (howeStratumSet m r k) := by
  rw [Set.disjoint_left]
  exact fun T hTj hTk ↦ hjk (Fin.ext (hTj.2.symm.trans hTk.2))

/-- The union of the $m + 1$ Howe strata equals the rank-$\le m$ positive-semidefinite cone. -/
theorem iUnion_howeStratumSet (m r : ℕ) :
    (⋃ k : Fin (m + 1), howeStratumSet m r k) = singConeSet m r := by
  ext T
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨k, hPos, hRk⟩ ↦ ⟨hPos, hRk ▸ Nat.le_of_lt_succ k.isLt⟩,
    fun ⟨hPos, hLe⟩ ↦ ⟨⟨T.rank, Nat.lt_succ_of_le hLe⟩, hPos, rfl⟩⟩

theorem leviCongr_mem_stratum_iff {m r : ℕ} (k : Fin (m + 1))
    {g T : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnit g.det) :
    leviCongr g T ∈ howeStratumSet m r k ↔ T ∈ howeStratumSet m r k := by
  change (leviCongr g T).PosSemidef ∧ (leviCongr g T).rank = k.val ↔
    T.PosSemidef ∧ T.rank = k.val
  rw [rank_leviCongr_eq hg T]
  have hRec : leviCongr g⁻¹ (leviCongr g T) = T := by
    rw [← leviCongr_mul, Matrix.mul_nonsing_inv g hg, leviCongr_one]
  exact ⟨fun ⟨hPos, hRk⟩ ↦ ⟨hRec ▸ posSemidef_leviCongr g⁻¹ hPos, hRk⟩,
    fun ⟨hPos, hRk⟩ ↦ ⟨posSemidef_leviCongr g hPos, hRk⟩⟩

theorem leviCongr_mem_cone_iff {m r : ℕ} {g T : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnit g.det) :
    leviCongr g T ∈ singConeSet m r ↔ T ∈ singConeSet m r := by
  rw [← iUnion_howeStratumSet]
  simp only [Set.mem_iUnion, leviCongr_mem_stratum_iff _ hg]

/-- Every positive-definite Gram matrix $H \in M_{m \times m}(\mathbb{C})$ realizes all $m + 1$
Howe rank strata via `stratumFrame` when $m \le r$. -/
theorem stratumFrame_mem_stratum {m r : ℕ} (hle : m ≤ r)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef) (k : Fin (m + 1)) :
    hermMoment (stratumFrame m r k) H ∈ howeStratumSet m r k :=
  ⟨posSemidef_hermMoment (stratumFrame m r k) hH.posSemidef,
    (rank_hermMoment_eq_frame (stratumFrame m r k) hH).trans (rank_stratumFrame hle k)⟩

/-- Corank profile along the $k$-th Howe stratum when $2 \le m < r$: every $T \in \mathcal{S}_k$
is singular Hermitian of corank $r - k \ge r - m \ge 1$. -/
theorem corank_of_mem_stratum {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r) (k : Fin (m + 1))
    {T : Matrix (Fin r) (Fin r) ℂ} (hT : T ∈ howeStratumSet m r k) :
    3 ≤ Nat.card (Fin (m + 1)) ∧ 1 ≤ r - m ∧ hermCorank T = r - k.val ∧ IsSingHerm T := by
  have hkLe : k.val ≤ m := Nat.le_of_lt_succ k.isLt
  have hCorEq : hermCorank T = r - k.val := congrArg (r - ·) hT.2
  have hSing : IsSingHerm T := (isSingHerm_iff_corank T).mpr ⟨hT.1.isHermitian, by omega⟩
  exact ⟨(card_howeStrata hm).2, by omega, hCorEq, hSing⟩

/-- Exact attainment of maximal singular rank $k = m$ (`Fin.last m`) by `blockPadHerm H` when
$2 \le m < r$ and $H$ is positive-definite. -/
theorem maxStratum_blockPad {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef) :
    blockPadHerm (r := r) H ∈ howeStratumSet m r (Fin.last m) ∧
      hermCorank (blockPadHerm (r := r) H) = r - m ∧
      IsSingHerm (blockPadHerm (r := r) H) := by
  have hle : m ≤ r := Nat.le_of_lt hmr
  have hMem : blockPadHerm (r := r) H ∈ howeStratumSet m r (Fin.last m) := by
    rw [← hermMoment_embedFrame H, ← stratumFrame_last_eq]
    exact stratumFrame_mem_stratum hle hH (Fin.last m)
  have hCor := corank_of_mem_stratum hm hmr (Fin.last m) hMem
  exact ⟨hMem, hCor.2.2.1, hCor.2.2.2⟩

/-- Rallis-Schiffmann moment-cone characterization: over $\mathbb{C}$,
$T \in M_{r \times r}(\mathbb{C})$ lies in `singConeSet m r` if and only if $T = X^* H X$ for some
frame $X \in M_{m \times r}(\mathbb{C})$ and positive-semidefinite $H$. -/
theorem mem_singConeSet_iff_moment {m r : ℕ} (T : Matrix (Fin r) (Fin r) ℂ) :
    T ∈ singConeSet m r ↔
      ∃ (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
        H.PosSemidef ∧ T = hermMoment X H := by
  classical
  constructor
  · rintro ⟨hPos, hRk⟩
    have hHerm : T.IsHermitian := hPos.isHermitian
    let U : Matrix (Fin r) (Fin r) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
    let eig : Fin r → ℝ := hHerm.eigenvalues
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (eig i : ℂ))
    have hSpec : T = U * D * U.conjTranspose := by
      have hST := hHerm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hST
      exact hST
    have hUMul : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    have hUUnit : IsUnit U :=
      ⟨⟨U, U.conjTranspose, Unitary.coe_mul_star_self hHerm.eigenvectorUnitary, hUMul⟩, rfl⟩
    have hUDet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hUUnit
    have hDRk : D.rank ≤ m := by
      have hDConj : leviCongr U T = D := by
        rw [leviCongr, hSpec]
        calc
          U.conjTranspose * (U * D * U.conjTranspose) * U
              = (U.conjTranspose * U) * D * (U.conjTranspose * U) := by simp only [Matrix.mul_assoc]
          _ = D := by rw [hUMul, Matrix.one_mul, Matrix.mul_one]
      exact (hDConj ▸ rank_leviCongr_eq hUDet T).trans_le hRk
    let S := { i : Fin r // (eig i : ℂ) ≠ 0 }
    have hCardS : Fintype.card S ≤ m :=
      (Matrix.rank_diagonal (fun i ↦ (eig i : ℂ))).symm.trans_le hDRk
    let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let emb : S → Fin m := fun s ↦ Fin.castLE hCardS (eS s)
    have hEmbInj : Function.Injective emb := (Fin.castLE_injective hCardS).comp eS.injective
    let X : Matrix (Fin m) (Fin r) ℂ := Matrix.of fun a j ↦
      ∑ s : S, if emb s = a then (Real.sqrt (eig s.1) : ℂ) * star (U j s.1) else 0
    refine ⟨X, 1, Matrix.PosDef.one.posSemidef, ?_⟩
    ext i j
    rw [hSpec]
    simp only [hermMoment, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply, X,
      Matrix.of_apply, D, Matrix.diagonal_apply]
    have hLHS :
        (∑ a : Fin m,
          star (∑ s : S,
            if emb s = a then (Real.sqrt (eig s.1) : ℂ) * star (U i s.1) else 0) *
          (∑ t : S,
            if emb t = a then (Real.sqrt (eig t.1) : ℂ) * star (U j t.1) else 0)) =
        ∑ s : S, U i s.1 * (eig s.1 : ℂ) * star (U j s.1) := by
      trans (∑ s : S, ∑ t : S, ∑ a : Fin m,
        star (if emb s = a then (Real.sqrt (eig s.1) : ℂ) * star (U i s.1) else 0) *
          (if emb t = a then (Real.sqrt (eig t.1) : ℂ) * star (U j t.1) else 0))
      · trans (∑ a : Fin m, ∑ s : S, ∑ t : S,
          star (if emb s = a then (Real.sqrt (eig s.1) : ℂ) * star (U i s.1) else 0) *
            (if emb t = a then (Real.sqrt (eig t.1) : ℂ) * star (U j t.1) else 0))
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single (emb s)]
          · simp only [↓reduceIte]
            rw [star_mul', star_star]
            have hConjR : star ((Real.sqrt (eig s.1) : ℝ) : ℂ) = (Real.sqrt (eig s.1) : ℂ) :=
              Complex.conj_ofReal _
            rw [hConjR]
            have hSq : (Real.sqrt (eig s.1) : ℂ) * (Real.sqrt (eig s.1) : ℂ) = (eig s.1 : ℂ) := by
              norm_cast
              exact Real.mul_self_sqrt (hPos.eigenvalues_nonneg s.1)
            calc
              ((Real.sqrt (eig s.1) : ℂ) * U i s.1) * ((Real.sqrt (eig s.1) : ℂ) * star (U j s.1))
                  = U i s.1 * ((Real.sqrt (eig s.1) : ℂ) * (Real.sqrt (eig s.1) : ℂ)) *
                      star (U j s.1) := by ring
              _ = U i s.1 * (eig s.1 : ℂ) * star (U j s.1) := by rw [hSq]
          · exact fun a _ ha ↦ by simp [ha.symm]
          · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
        · intro t _ hts
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          by_cases hsa : emb s = a
          · have hta : emb t ≠ a := fun h ↦ hts (hEmbInj (h.trans hsa.symm))
            simp [hta]
          · simp [hsa]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    rw [hLHS]
    have hRHS :
        (∑ x : Fin r, (∑ y : Fin r, U i y * if y = x then (eig y : ℂ) else 0) *
          star (U j x)) =
        ∑ x : Fin r, U i x * (eig x : ℂ) * star (U j x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · exact fun y _ hyx ↦ by simp [hyx]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    rw [hRHS, ← Finset.sum_subtype (Finset.univ.filter fun x : Fin r ↦ (eig x : ℂ) ≠ 0)
      (by simp) (fun x ↦ U i x * (eig x : ℂ) * star (U j x))]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hxNot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hxNot
    simp [hxNot]
  · rintro ⟨X, H, hH, rfl⟩
    exact ⟨posSemidef_hermMoment X hH, rank_hermMoment_le_dim X H⟩

/-! ### Siegel-Fourier Expansions and J.-S. Li Singular Characterization -/

/-- Automorphic Siegel-Fourier expansion data on $U(r, r)$ along the abelian Hermitian unipotent
radical, bundling Fourier coefficients `coeff` at $1_r$ and the Siegel Levi character factor
`leviScale` on $M_{r \times r}(\mathbb{C})$. -/
structure SiegelFourierFamily (r : ℕ) where
  /-- Unipotent Fourier-Whittaker mode functional $T \mapsto W_T(\Phi)$ at $1_r$. -/
  coeff : Matrix (Fin r) (Fin r) ℂ → ℂ
  /-- Determinantal Siegel Levi character factor $g \mapsto \nu(g)$. -/
  leviScale : Matrix (Fin r) (Fin r) ℂ → ℂ

/-- Siegel Levi-translated Fourier coefficient $(g, T) \mapsto \nu(g)\, W_{g^* T g}(\Phi)$. -/
noncomputable def leviTranslate {r : ℕ} (F : SiegelFourierFamily r)
    (g T : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  F.leviScale g * F.coeff (leviCongr g T)

/-- Isolated Howe rank-$k$ Fourier component of `F` for $k \in \mathrm{Fin}(m + 1)$. -/
noncomputable def stratumPiece (m : ℕ) {r : ℕ} (F : SiegelFourierFamily r)
    (k : Fin (m + 1)) (T : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  @ite ℂ (T ∈ howeStratumSet m r k) (Classical.propDecidable _) (F.coeff T) 0

/-- Reconstructed low-rank singular Fourier sum across the $m + 1$ strata $0 \le k \le m$. -/
noncomputable def singSum (m : ℕ) {r : ℕ} (F : SiegelFourierFamily r)
    (T : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∑ k : Fin (m + 1), stratumPiece m F k T

/-- Admissibility predicate for Siegel-Fourier families: positive-semidefinite Hermitian cone
support and multiplicative $\mathrm{GL}_r(\mathbb{C})$-support of `leviScale`. -/
def IsAdmissibleSiegel {r : ℕ} (F : SiegelFourierFamily r) : Prop :=
  (∀ T, ¬ T.PosSemidef → F.coeff T = 0) ∧
    F.leviScale 1 = 1 ∧
    (∀ g₁ g₂, F.leviScale (g₁ * g₂) = F.leviScale g₁ * F.leviScale g₂) ∧
    ∀ g, IsUnit g.det ↔ F.leviScale g ≠ 0

/-- J.-S. Li / Howe singular rank-$\le m$ condition on an admissible Siegel-Fourier family. -/
def IsHoweSingular (m : ℕ) {r : ℕ} (F : SiegelFourierFamily r) : Prop :=
  IsAdmissibleSiegel F ∧ ∀ T, T ∉ singConeSet m r → F.coeff T = 0

/-- Exact singular rank $m$ predicate: `F` has Howe rank $\le m$ and admits a nonvanishing Fourier
mode on the top singular stratum $k = m$. -/
def AttainsMaxRank (m : ℕ) {r : ℕ} (F : SiegelFourierFamily r) : Prop :=
  IsHoweSingular m F ∧ ∃ T ∈ howeStratumSet m r (Fin.last m), F.coeff T ≠ 0

/-- Evaluation of `leviTranslate` at the identity Levi element $1_r$. -/
theorem leviTranslate_one {r : ℕ} {F : SiegelFourierFamily r}
    (hF : IsAdmissibleSiegel F) (T : Matrix (Fin r) (Fin r) ℂ) :
    leviTranslate F 1 T = F.coeff T := by rw [leviTranslate, hF.2.1, leviCongr_one, one_mul]

/-- Multiplicative cocycle law for `leviTranslate` along Siegel Levi products $g_1 g_2$. -/
theorem leviTranslate_mul {r : ℕ} {F : SiegelFourierFamily r}
    (hF : IsAdmissibleSiegel F) (g₁ g₂ T : Matrix (Fin r) (Fin r) ℂ) :
    leviTranslate F (g₁ * g₂) T = F.leviScale g₁ * leviTranslate F g₂ (leviCongr g₁ T) := by
  rw [leviTranslate, leviTranslate, hF.2.2.1, leviCongr_mul, mul_assoc]

/-- On singular Levi matrices $\det g = 0$, `F.leviScale g` vanishes for admissible `F`. -/
theorem leviScale_eq_zero_of_sing {r : ℕ} {F : SiegelFourierFamily r}
    (hF : IsAdmissibleSiegel F) {g : Matrix (Fin r) (Fin r) ℂ} (hg : g.det = 0) :
    F.leviScale g = 0 := by
  by_contra hNe
  exact ((hF.2.2.2 g).mpr hNe).ne_zero hg

theorem leviTranslate_eq_zero_iff {r : ℕ} {F : SiegelFourierFamily r}
    (hF : IsAdmissibleSiegel F) {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : IsUnit g.det) (T : Matrix (Fin r) (Fin r) ℂ) :
    leviTranslate F g T = 0 ↔ F.coeff (leviCongr g T) = 0 := by
  rw [leviTranslate, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left ((hF.2.2.2 g).mp hg), Or.inr⟩

/-- Every active mode of an admissible Siegel-Fourier family is Hermitian. -/
theorem coeff_zero_of_not_herm {r : ℕ} {F : SiegelFourierFamily r}
    (hF : IsAdmissibleSiegel F) {T : Matrix (Fin r) (Fin r) ℂ} (hT : ¬ T.IsHermitian) :
    F.coeff T = 0 := hF.1 T (fun hPos ↦ hT hPos.isHermitian)

/-- J.-S. Li singular-rank characterization: an admissible Siegel-Fourier family is Howe singular
of rank $\le m$ if and only if all Fourier coefficients of rank $> m$ vanish identically. -/
theorem isHoweSingular_iff {m r : ℕ} (F : SiegelFourierFamily r) :
    IsHoweSingular m F ↔ IsAdmissibleSiegel F ∧ ∀ T, m < T.rank → F.coeff T = 0 := by
  constructor
  · rintro ⟨hAdm, hCone⟩
    exact ⟨hAdm, fun T hGt ↦ hCone T fun hMem ↦ Nat.not_lt_of_ge hMem.2 hGt⟩
  · rintro ⟨hAdm, hVan⟩
    refine ⟨hAdm, fun T hNot ↦ ?_⟩
    by_cases hPos : T.PosSemidef
    · exact hVan T (Nat.lt_of_not_ge fun hLe ↦ hNot ⟨hPos, hLe⟩)
    · exact hAdm.1 T hPos

/-- Equivalence between Howe singular rank $\le m$ and Rallis-Schiffmann oscillator moment-cone
support over $\mathbb{C}$. -/
theorem isHoweSingular_iff_moment {m r : ℕ} (F : SiegelFourierFamily r) :
    IsHoweSingular m F ↔
      IsAdmissibleSiegel F ∧
        ∀ T, F.coeff T ≠ 0 →
          ∃ (X : Matrix (Fin m) (Fin r) ℂ) (H : Matrix (Fin m) (Fin m) ℂ),
            H.PosSemidef ∧ T = hermMoment X H := by
  constructor
  · rintro ⟨hAdm, hCone⟩
    refine ⟨hAdm, fun T hNe ↦ (mem_singConeSet_iff_moment T).mp ?_⟩
    by_contra hNot
    exact hNe (hCone T hNot)
  · rintro ⟨hAdm, hMom⟩
    refine ⟨hAdm, fun T hNot ↦ ?_⟩
    by_contra hNe
    exact hNot ((mem_singConeSet_iff_moment T).mpr (hMom T hNe))

/-- Outside `singConeSet m r`, the finite stratum sum `singSum m F T` vanishes identically. -/
theorem singSum_eq_zero_of_not_mem {m r : ℕ} (F : SiegelFourierFamily r)
    {T : Matrix (Fin r) (Fin r) ℂ} (hNot : T ∉ singConeSet m r) :
    singSum m F T = 0 := by
  classical
  unfold singSum stratumPiece
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hkNot : T ∉ howeStratumSet m r k := fun hkMem ↦
    hNot ((iUnion_howeStratumSet m r) ▸ Set.mem_iUnion.mpr ⟨k, hkMem⟩)
  simp [hkNot]

/-- Inside `singConeSet m r`, `singSum m F T` recovers `F.coeff T` via the unique stratum
$k = \mathrm{rank}(T)$. -/
theorem singSum_eq_coeff_of_mem {m r : ℕ} (F : SiegelFourierFamily r)
    {T : Matrix (Fin r) (Fin r) ℂ} (hMem : T ∈ singConeSet m r) :
    singSum m F T = F.coeff T := by
  classical
  unfold singSum stratumPiece
  let k₀ : Fin (m + 1) := ⟨T.rank, Nat.lt_succ_of_le hMem.2⟩
  rw [Finset.sum_eq_single k₀]
  · have hk₀ : T ∈ howeStratumSet m r k₀ := ⟨hMem.1, rfl⟩
    simp [hk₀]
  · intro k _ hkNe
    have hkNot : T ∉ howeStratumSet m r k := fun hkMem ↦ hkNe (Fin.ext hkMem.2.symm)
    simp [hkNot]
  · exact fun hAbs ↦ False.elim (hAbs (Finset.mem_univ k₀))

/-- Finite Howe stratum decomposition criterion: for an admissible Siegel-Fourier family `F`,
`IsHoweSingular m F` holds iff $W_T(\Phi) = \sum_{k = 0}^m W_T^{(k)}(\Phi)$ for all $T$. -/
theorem coeff_eq_singSum_iff {m r : ℕ} {F : SiegelFourierFamily r} (hAdm : IsAdmissibleSiegel F) :
    IsHoweSingular m F ↔ ∀ T, F.coeff T = singSum m F T := by
  constructor
  · intro hSing T
    by_cases hMem : T ∈ singConeSet m r
    · exact (singSum_eq_coeff_of_mem F hMem).symm
    · rw [hSing.2 T hMem, singSum_eq_zero_of_not_mem F hMem]
  · exact fun hEq ↦ ⟨hAdm, fun T hNot ↦ (hEq T).trans (singSum_eq_zero_of_not_mem F hNot)⟩

/-- Levi equivariance of `stratumPiece m F k` along modes inside the $k$-th Howe stratum. -/
theorem stratumPiece_leviCongr_mem {m r : ℕ} (F : SiegelFourierFamily r) (k : Fin (m + 1))
    {g T : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnit g.det) (hMem : T ∈ howeStratumSet m r k) :
    F.leviScale g * stratumPiece m F k (leviCongr g T) = leviTranslate F g T := by
  classical
  have hCongrMem : leviCongr g T ∈ howeStratumSet m r k :=
    (leviCongr_mem_stratum_iff k hg).mpr hMem
  simp [stratumPiece, hCongrMem, leviTranslate]

/-- Vanishing of all modes of rank $> m$ and all Levi translates for any Howe singular
Siegel-Fourier family in the low-rank regime $2 \le m < r$. -/
theorem vanish_highRank_of_sing {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {F : SiegelFourierFamily r} (hSing : IsHoweSingular m F)
    (g : Matrix (Fin r) (Fin r) ℂ) {T : Matrix (Fin r) (Fin r) ℂ} (hGt : m < T.rank) :
    3 ≤ Nat.card (Fin (m + 1)) ∧ 1 ≤ r - m ∧ F.coeff T = 0 ∧ leviTranslate F g T = 0 := by
  have hVan := (isHoweSingular_iff F).mp hSing
  have hZeroG : leviTranslate F g T = 0 := by
    by_cases hg : g.det = 0
    · simp [leviTranslate, leviScale_eq_zero_of_sing hSing.1 hg]
    · have hgU : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
      have hGtCongr : m < (leviCongr g T).rank := (rank_leviCongr_eq hgU T).symm ▸ hGt
      simp [leviTranslate, hVan.2 (leviCongr g T) hGtCongr]
  exact ⟨(card_howeStrata hm).2, by omega, hVan.2 T hGt, hZeroG⟩

/-- Identical vanishing of all nonsingular Whittaker-Fourier coefficients ($\det T \ne 0$) and all
Levi translates for any Howe singular Siegel-Fourier family when $2 \le m < r$. -/
theorem vanish_nonsing_of_sing {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {F : SiegelFourierFamily r} (hSing : IsHoweSingular m F)
    (g : Matrix (Fin r) (Fin r) ℂ) {T : Matrix (Fin r) (Fin r) ℂ} (hDet : T.det ≠ 0) :
    1 ≤ r - m ∧ T.rank = r ∧ F.coeff T = 0 ∧ leviTranslate F g T = 0 := by
  have hRkT : T.rank = r := rank_eq_of_isUnit_det (isUnit_iff_ne_zero.mpr hDet)
  have hHigh := vanish_highRank_of_sing hm hmr hSing g (hRkT ▸ hmr)
  exact ⟨hHigh.2.1, hRkT, hHigh.2.2.1, hHigh.2.2.2⟩

/-- Structural dichotomy for `AttainsMaxRank m F` when $2 \le m < r$: `F` vanishes on the entire
nonsingular Hermitian locus while admitting a singular Hermitian mode of exact rank $m$, and
`F.coeff ≠ F.leviScale`. -/
theorem attainsMaxRank_dichotomy {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {F : SiegelFourierFamily r} (hMax : AttainsMaxRank m F) :
    (∀ T, IsNonsingHerm T → F.coeff T = 0) ∧
      (∃ T, IsSingHerm T ∧ T.rank = m ∧ F.coeff T ≠ 0) ∧
      F.coeff ≠ F.leviScale := by
  refine ⟨fun T hN ↦ (vanish_nonsing_of_sing hm hmr hMax.1 1 hN.2.ne_zero).2.2.1, ?_, ?_⟩
  · rcases hMax.2 with ⟨T, hMem, hNe⟩
    exact ⟨T, (corank_of_mem_stratum hm hmr (Fin.last m) hMem).2.2.2, hMem.2, hNe⟩
  · intro hEq
    have hOneDet : (1 : Matrix (Fin r) (Fin r) ℂ).det ≠ 0 := by simp
    have hZero : F.coeff 1 = 0 := (vanish_nonsing_of_sing hm hmr hMax.1 1 hOneDet).2.2.1
    exact zero_ne_one (hZero.symm.trans ((congr_fun hEq 1).trans hMax.1.1.2.1))

/-! ### Global Unitary Theta Lifts and the Rallis-Li Vanishing Theorem -/

/-- Global unitary theta lift packet $\Theta_{V, r}$ for the dual pair $(U(m), U(r, r))$. -/
structure ThetaLiftPacket (m r : ℕ) where
  /-- Inner Hermitian Gram form $H \in M_{m \times m}(\mathbb{C})$ on $V \simeq \mathbb{C}^m$. -/
  gram : Matrix (Fin m) (Fin m) ℂ
  /-- Schwartz frame representatives $X_k \in M_{m \times r}(\mathbb{C})$ for $0 \le k \le m$. -/
  schwartzFrame : Fin (m + 1) → Matrix (Fin m) (Fin r) ℂ
  /-- Complex automorphic oscillator pairing weights $c_k \in \mathbb{C}$. -/
  orbitWeight : Fin (m + 1) → ℂ
  /-- Determinantal Siegel Levi weight exponent $\ell \in \mathbb{N}$. -/
  leviPower : ℕ

/-- Moment Fourier index $T_k = X_k^* H X_k$ attached to the $k$-th frame of `P`. -/
noncomputable def thetaMode {m r : ℕ} (P : ThetaLiftPacket m r)
    (k : Fin (m + 1)) : Matrix (Fin r) (Fin r) ℂ := hermMoment (P.schwartzFrame k) P.gram

/-- Global Siegel-Fourier coefficient $W_T(\Theta_{V, r}(P))$ over fibers $X_k^* H X_k = T$. -/
noncomputable def thetaCoeff {m r : ℕ} (P : ThetaLiftPacket m r)
    (T : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ∑ k : Fin (m + 1), @ite ℂ (thetaMode P k = T) (Classical.propDecidable _) (P.orbitWeight k) 0

/-- Induced automorphic `SiegelFourierFamily r` attached to a `ThetaLiftPacket m r`. -/
noncomputable def thetaSiegel {m r : ℕ} (P : ThetaLiftPacket m r) : SiegelFourierFamily r :=
  ⟨thetaCoeff P, fun g ↦ g.det ^ P.leviPower⟩

/-- Canonical `ThetaLiftPacket m r` built from `stratumFrame m r`. -/
def canonicalPacket {m r : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
    (w : Fin (m + 1) → ℂ) (ℓ : ℕ) : ThetaLiftPacket m r := ⟨H, stratumFrame m r, w, ℓ⟩

/-- Admissibility predicate for unitary theta lift packets across the $m + 1$ Howe strata. -/
def IsAdmissibleTheta {m r : ℕ} (P : ThetaLiftPacket m r) : Prop :=
  P.gram.PosDef ∧ 1 ≤ P.leviPower ∧
    ∀ k : Fin (m + 1), (thetaMode P k).rank = k.val ∧ P.orbitWeight k ≠ 0

@[scoped simp] theorem thetaSiegel_coeff {m r : ℕ} (P : ThetaLiftPacket m r) :
    (thetaSiegel P).coeff = thetaCoeff P := rfl

@[scoped simp] theorem thetaSiegel_leviScale {m r : ℕ} (P : ThetaLiftPacket m r)
    (g : Matrix (Fin r) (Fin r) ℂ) : (thetaSiegel P).leviScale g = g.det ^ P.leviPower := rfl

/-- Every `thetaMode P k` has matrix rank at most $m$. -/
theorem rank_thetaMode_le {m r : ℕ} (P : ThetaLiftPacket m r) (k : Fin (m + 1)) :
    (thetaMode P k).rank ≤ m := rank_hermMoment_le_dim (P.schwartzFrame k) P.gram

/-- When `P.gram` is positive-semidefinite, every `thetaMode P k` lies in `singConeSet m r`. -/
theorem thetaMode_mem_cone {m r : ℕ} {P : ThetaLiftPacket m r}
    (hG : P.gram.PosSemidef) (k : Fin (m + 1)) : thetaMode P k ∈ singConeSet m r :=
  ⟨posSemidef_hermMoment (P.schwartzFrame k) hG, rank_thetaMode_le P k⟩

/-- High-rank vanishing: $W_T(\Theta_{V, r}(P)) = 0$ whenever $\mathrm{rank}(T) > m$. -/
theorem thetaCoeff_eq_zero_of_gt {m r : ℕ} (P : ThetaLiftPacket m r)
    {T : Matrix (Fin r) (Fin r) ℂ} (hGt : m < T.rank) : thetaCoeff P T = 0 := by
  classical
  unfold thetaCoeff
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hNe : thetaMode P k ≠ T := fun hEq ↦ Nat.not_lt_of_ge (hEq ▸ rank_thetaMode_le P k) hGt
  simp [hNe]

/-- Oscillator cone support: when `P.gram` is positive-semidefinite, active modes lie in
`singConeSet m r`. -/
theorem thetaCoeff_mem_cone {m r : ℕ} {P : ThetaLiftPacket m r}
    (hG : P.gram.PosSemidef) {T : Matrix (Fin r) (Fin r) ℂ} (hNe : thetaCoeff P T ≠ 0) :
    T ∈ singConeSet m r := by
  classical
  unfold thetaCoeff at hNe
  obtain ⟨k, _, hkNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNe
  by_cases hEq : thetaMode P k = T
  · exact hEq ▸ thetaMode_mem_cone hG k
  · simp [hEq] at hkNe

/-- Positive-semidefinite Gram form and positive Levi exponent yield an admissible Siegel family. -/
theorem isAdmissible_thetaSiegel {m r : ℕ} {P : ThetaLiftPacket m r}
    (hG : P.gram.PosSemidef) (hPow : 1 ≤ P.leviPower) : IsAdmissibleSiegel (thetaSiegel P) := by
  have hPowNe : P.leviPower ≠ 0 := by omega
  refine ⟨fun T hNotPos ↦ ?_, by simp [thetaSiegel],
    fun g₁ g₂ ↦ by simp [thetaSiegel, Matrix.det_mul, mul_pow],
    fun g ↦ by simp only [thetaSiegel, isUnit_iff_ne_zero, ne_eq, pow_eq_zero_iff hPowNe]⟩
  by_contra hNe
  exact hNotPos (thetaCoeff_mem_cone hG hNe).1

/-- Positive-semidefinite Gram form and positive Levi exponent yield Howe singular rank $\le m$. -/
theorem isHoweSing_thetaSiegel {m r : ℕ} {P : ThetaLiftPacket m r}
    (hG : P.gram.PosSemidef) (hPow : 1 ≤ P.leviPower) : IsHoweSingular m (thetaSiegel P) :=
  ⟨isAdmissible_thetaSiegel hG hPow,
    fun T hNot ↦ by by_contra hNe
                    exact hNot (thetaCoeff_mem_cone hG hNe)⟩

/-- Rallis-Li high-rank vanishing theorem for global unitary theta lifts: when $2 \le m < r$ and
$1 \le \ell$, every mode $T$ of rank $k$ with $m < k \le r$ and all its Siegel Levi translates
vanish identically. -/
theorem rallis_li_highRank_vanish {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {P : ThetaLiftPacket m r} (hPow : 1 ≤ P.leviPower)
    (g : Matrix (Fin r) (Fin r) ℂ) {T : Matrix (Fin r) (Fin r) ℂ} (hGt : m < T.rank) :
    3 ≤ Nat.card (Fin (m + 1)) ∧ 1 ≤ r - m ∧
      thetaCoeff P T = 0 ∧ leviTranslate (thetaSiegel P) g T = 0 := by
  have hPowNe : P.leviPower ≠ 0 := by omega
  have hZeroG : leviTranslate (thetaSiegel P) g T = 0 := by
    by_cases hg : g.det = 0
    · simp [leviTranslate, thetaSiegel, hg, zero_pow hPowNe]
    · have hgU : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
      have hGtG : m < (leviCongr g T).rank := (rank_leviCongr_eq hgU T).symm ▸ hGt
      simp [leviTranslate, thetaSiegel, thetaCoeff_eq_zero_of_gt P hGtG]
  exact ⟨(card_howeStrata hm).2, by omega, thetaCoeff_eq_zero_of_gt P hGt, hZeroG⟩

/-- Rallis-Li nonsingular Whittaker-Fourier vanishing theorem (J.-S. Li, Thm. 2.1 & Sec. 5): in the
strict low-rank regime $2 \le m < r$ with $1 \le \ell$, every nonsingular Fourier coefficient
($\det T \ne 0$) and every Siegel Levi translate of $\Theta_{V, r}(P)$ vanishes identically. -/
theorem rallis_li_nonsing_vanish {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {P : ThetaLiftPacket m r} (hPow : 1 ≤ P.leviPower)
    (g : Matrix (Fin r) (Fin r) ℂ) {T : Matrix (Fin r) (Fin r) ℂ} (hDet : T.det ≠ 0) :
    1 ≤ r - m ∧ T.rank = r ∧
      thetaCoeff P T = 0 ∧ leviTranslate (thetaSiegel P) g T = 0 := by
  have hRkT : T.rank = r := rank_eq_of_isUnit_det (isUnit_iff_ne_zero.mpr hDet)
  have hHigh := rallis_li_highRank_vanish hm hmr hPow g (hRkT ▸ hmr)
  exact ⟨hHigh.2.1, hRkT, hHigh.2.2.1, hHigh.2.2.2⟩

/-- Determinantal singularity of every frame moment mode `thetaMode P k` when $2 \le m < r$. -/
theorem det_thetaMode_eq_zero {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    (P : ThetaLiftPacket m r) (k : Fin (m + 1)) :
    (thetaMode P k).det = 0 ∧ ¬ IsNonsingHerm (thetaMode P k) :=
  ⟨det_hermMoment_eq_zero hm hmr (P.schwartzFrame k) P.gram,
    not_isNonsing_hermMoment hm hmr (P.schwartzFrame k) P.gram⟩

/-- For any admissible theta packet, `thetaMode P` injects $\mathrm{Fin}(m + 1)$ into distinct
Hermitian Fourier modes separated by matrix rank. -/
theorem thetaMode_injective {m r : ℕ} {P : ThetaLiftPacket m r} (hP : IsAdmissibleTheta P) :
    Function.Injective (thetaMode P) := fun j k hEq ↦
  Fin.ext (((hP.2.2 j).1.symm.trans (congrArg Matrix.rank hEq)).trans (hP.2.2 k).1)

/-- For any admissible theta packet, the $k$-th moment mode belongs to the $k$-th Howe stratum. -/
theorem thetaMode_mem_stratum {m r : ℕ} {P : ThetaLiftPacket m r}
    (hP : IsAdmissibleTheta P) (k : Fin (m + 1)) : thetaMode P k ∈ howeStratumSet m r k :=
  ⟨posSemidef_hermMoment (P.schwartzFrame k) hP.1.posSemidef, (hP.2.2 k).1⟩

/-- Exact Fourier inversion $W_{T_k}(\Theta_{V, r}(P)) = c_k$ for an admissible theta packet. -/
theorem thetaCoeff_thetaMode {m r : ℕ} {P : ThetaLiftPacket m r}
    (hP : IsAdmissibleTheta P) (k : Fin (m + 1)) :
    thetaCoeff P (thetaMode P k) = P.orbitWeight k := by
  classical
  unfold thetaCoeff
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hNe : thetaMode P j ≠ thetaMode P k := fun h ↦ hjk (thetaMode_injective hP h)
    simp [hNe]
  · exact fun hAbs ↦ False.elim (hAbs (Finset.mem_univ k))

/-- Exact stratum piece evaluation at `thetaMode P k` for an admissible theta packet. -/
theorem stratumPiece_thetaMode {m r : ℕ} {P : ThetaLiftPacket m r}
    (hP : IsAdmissibleTheta P) (k : Fin (m + 1)) :
    stratumPiece m (thetaSiegel P) k (thetaMode P k) = P.orbitWeight k := by
  classical
  unfold stratumPiece
  have hMem : thetaMode P k ∈ howeStratumSet m r k := thetaMode_mem_stratum hP k
  simp [hMem, thetaCoeff_thetaMode hP k]

/-- Every admissible theta packet attains exact maximal Howe rank $m$. -/
theorem attainsMaxRank_thetaSiegel {m r : ℕ} {P : ThetaLiftPacket m r} (hP : IsAdmissibleTheta P) :
    AttainsMaxRank m (thetaSiegel P) := by
  refine ⟨isHoweSing_thetaSiegel hP.1.posSemidef hP.2.1, ?_⟩
  refine ⟨thetaMode P (Fin.last m), thetaMode_mem_stratum hP (Fin.last m), ?_⟩
  rw [thetaSiegel_coeff, thetaCoeff_thetaMode hP (Fin.last m)]
  exact (hP.2.2 (Fin.last m)).2

/-- Top-stratum corank and nonvanishing profile for an admissible theta packet in $2 \le m < r$. -/
theorem thetaPacket_max_corank {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {P : ThetaLiftPacket m r} (hP : IsAdmissibleTheta P) :
    (thetaMode P (Fin.last m)).rank = m ∧
      hermCorank (thetaMode P (Fin.last m)) = r - m ∧
      IsSingHerm (thetaMode P (Fin.last m)) ∧
      thetaCoeff P (thetaMode P (Fin.last m)) ≠ 0 := by
  have hMem := thetaMode_mem_stratum hP (Fin.last m)
  have hCor := corank_of_mem_stratum hm hmr (Fin.last m) hMem
  have hCoeff : thetaCoeff P (thetaMode P (Fin.last m)) ≠ 0 := by
    rw [thetaCoeff_thetaMode hP (Fin.last m)]
    exact (hP.2.2 (Fin.last m)).2
  exact ⟨hMem.2, hCor.2.2.1, hCor.2.2.2, hCoeff⟩

/-- Admissibility criterion for `canonicalPacket H w ℓ` whenever $m \le r$. -/
theorem isAdmTheta_canonical {m r : ℕ} (hle : m ≤ r)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef)
    {w : Fin (m + 1) → ℂ} (hw : ∀ k, w k ≠ 0) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsAdmissibleTheta (canonicalPacket (r := r) H w ℓ) ∧
      thetaMode (canonicalPacket (r := r) H w ℓ) (Fin.last m) = blockPadHerm H := by
  refine ⟨⟨hH, hℓ, fun k ↦ ⟨?_, hw k⟩⟩, ?_⟩
  · change (hermMoment (stratumFrame m r k) H).rank = k.val
    rw [rank_hermMoment_eq_frame (stratumFrame m r k) hH]
    exact rank_stratumFrame hle k
  · change hermMoment (stratumFrame m r (Fin.last m)) H = blockPadHerm H
    rw [stratumFrame_last_eq, hermMoment_embedFrame H]

/-! ### Sharpness Counterexamples and Low-Rank Ground Realizations -/

private theorem posDef_gram_factor {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} (hDet : B.det ≠ 0) :
    (B.conjTranspose * B).PosDef := by
  have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hDet)
  have hInj : Function.Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hUnit
  simpa only [Matrix.mul_one] using
    (Matrix.PosDef.one (n := Fin n) (R := ℂ)).conjTranspose_mul_mul_same hInj

/-- Sharpness of strict inequality $m < r$ for moment determinants: at the equal-rank boundary
$m = r \ge 2$, factorized Hermitian moments $X^* H X$ need not have vanishing determinant. -/
theorem sharp_eqRank_moment {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∀ (X H : Matrix (Fin r) (Fin r) ℂ), (hermMoment X H).det = 0 := by
  intro hAll
  have hrPos : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hr
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i : Fin r ↦ ((i.val + r : ℕ) : ℂ))
  have hDetD : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_right i.val hrPos))
  have hZero : (hermMoment 1 D).det = 0 := hAll 1 D
  rw [hermMoment_one_left] at hZero
  exact hDetD hZero

/-- Sharpness of strict inequality $m < r$ for unitary theta lifts: at the equal-rank boundary
$m = r \ge 2$, positive-definite theta packets admit nonvanishing nonsingular Fourier modes. -/
theorem sharp_eqRank_theta {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∀ (P : ThetaLiftPacket r r) (T : Matrix (Fin r) (Fin r) ℂ),
      P.gram.PosDef → IsNonsingHerm T → thetaCoeff P T = 0 := by
  intro hAll
  have hrThree : 3 ≤ r + 1 := Nat.succ_le_succ hr
  let w : Fin (r + 1) → ℂ := fun k ↦ ((k.val + 1 : ℕ) : ℂ)
  have hw : ∀ k, w k ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val)
  have hCan :=
    isAdmTheta_canonical (r := r) (le_refl r) (Matrix.PosDef.one (n := Fin r) (R := ℂ)) hw
      (le_refl 1)
  let P : ThetaLiftPacket r r := canonicalPacket 1 w 1
  have hLast : thetaMode P (Fin.last r) = 1 := by
    rw [hCan.2]
    ext i j
    simp [blockPadHerm, Matrix.one_apply, Fin.ext_iff]
  have hCoeff : thetaCoeff P 1 = ((r + 1 : ℕ) : ℂ) := by
    rw [← hLast, thetaCoeff_thetaMode hCan.1 (Fin.last r)]
    simp [canonicalPacket, w]
  have hZero : thetaCoeff P 1 = 0 :=
    hAll P 1 (Matrix.PosDef.one (n := Fin r) (R := ℂ)) ⟨Matrix.isHermitian_one, by simp⟩
  rw [hCoeff] at hZero
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hrThree))) hZero

/-- Sharpness distinguishing determinantal singularity from zero modes: for $2 \le m < r$ and
positive-definite $H$, `blockPadHerm H` has $\det = 0$ yet invertible minor $\det H \ne 0$ and
exact nonzero rank $m$. -/
theorem sharp_sing_minor_unit {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.PosDef) :
    IsSingHerm (blockPadHerm (r := r) H) ∧ IsUnit H.det ∧
      (blockPadHerm (r := r) H).rank = m ∧ blockPadHerm (r := r) H ≠ 0 := by
  have hMax := maxStratum_blockPad hm hmr hH
  have hHUnit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hNeZero : blockPadHerm (r := r) H ≠ 0 := by
    intro hZero
    have hRk : (blockPadHerm (r := r) H).rank = m := hMax.1.2
    rw [hZero, Matrix.rank_zero] at hRk
    omega
  exact ⟨hMax.2.2, hHUnit, hMax.1.2, hNeZero⟩

/-- Sharpness showing Howe singular Siegel-Fourier families do not vanish on all singular Hermitian
modes when $2 \le m < r$. -/
theorem sharp_not_vanish_sing {m r : ℕ} (hm : 2 ≤ m) (hmr : m < r) :
    ¬ ∀ (F : SiegelFourierFamily r) (T : Matrix (Fin r) (Fin r) ℂ),
      IsHoweSingular m F → IsSingHerm T → F.coeff T = 0 := by
  intro hAll
  let w : Fin (m + 1) → ℂ := fun k ↦ ((k.val + 1 : ℕ) : ℂ)
  have hw : ∀ k, w k ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val)
  have hCan :=
    isAdmTheta_canonical (r := r) (Nat.le_of_lt hmr) (Matrix.PosDef.one (n := Fin m) (R := ℂ)) hw
      (le_refl 1)
  let P := canonicalPacket (m := m) (r := r) 1 w 1
  have hMax : AttainsMaxRank m (thetaSiegel P) := attainsMaxRank_thetaSiegel hCan.1
  rcases (attainsMaxRank_dichotomy hm hmr hMax).2.1 with ⟨T, hSingT, _, hNeT⟩
  exact hNeT (hAll (thetaSiegel P) T hMax.1 hSingT)

/-- Canonical intermediate-rank positive-semidefinite block mode of exact rank $m + 1$ inside
$M_{r \times r}(\mathbb{C})$, built from $\mathrm{diag}(4, 9, \dots, (m + 2)^2)$. -/
def intermedBlockMode (m r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  blockPadHerm (m := m + 1) (r := r)
    ((Matrix.diagonal (fun i : Fin (m + 1) ↦ ((i.val + 2 : ℕ) : ℂ))).conjTranspose *
      Matrix.diagonal (fun i : Fin (m + 1) ↦ ((i.val + 2 : ℕ) : ℂ)))

private theorem posDef_intermed_inner (m : ℕ) :
    ((Matrix.diagonal (fun i : Fin (m + 1) ↦ ((i.val + 2 : ℕ) : ℂ))).conjTranspose *
      Matrix.diagonal (fun i : Fin (m + 1) ↦ ((i.val + 2 : ℕ) : ℂ))).PosDef := by
  apply posDef_gram_factor
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (i.val + 1))

/-- Intermediate singular rank $m + 1$ vanishing when $2 \le m$ and $m + 1 < r$:
`intermedBlockMode m r` is positive-semidefinite and singular ($\det = 0$), yet every rank-$\le m$
theta lift and Howe singular family vanishes at it. -/
theorem sharp_intermed_vanish {m r : ℕ} (hm : 2 ≤ m) (hmr : m + 1 < r)
    {F : SiegelFourierFamily r} (hSing : IsHoweSingular m F) (P : ThetaLiftPacket m r) :
    IsSingHerm (intermedBlockMode m r) ∧ (intermedBlockMode m r).rank = m + 1 ∧
      F.coeff (intermedBlockMode m r) = 0 ∧ thetaCoeff P (intermedBlockMode m r) = 0 := by
  have hm1 : 2 ≤ m + 1 := Nat.le_add_right_of_le hm
  have hMax := maxStratum_blockPad hm1 hmr (posDef_intermed_inner m)
  have hRk : (intermedBlockMode m r).rank = m + 1 := hMax.1.2
  have hGt : m < (intermedBlockMode m r).rank := by omega
  exact ⟨hMax.2.2, hRk, ((isHoweSingular_iff F).mp hSing).2 _ hGt, thetaCoeff_eq_zero_of_gt P hGt⟩

/-- Strictness of `singConeSet m r` inside the singular positive-semidefinite locus whenever
$2 \le m$ and $m + 1 < r$. -/
theorem sharp_sing_cone_strict {m r : ℕ} (hm : 2 ≤ m) (hmr : m + 1 < r) :
    ¬ ∀ T : Matrix (Fin r) (Fin r) ℂ,
      T.PosSemidef → IsSingHerm T → T ∈ singConeSet m r := by
  intro hAll
  have hm1 : 2 ≤ m + 1 := Nat.le_add_right_of_le hm
  have hInner := posDef_intermed_inner m
  have hMax := maxStratum_blockPad hm1 hmr hInner
  have hPos : (intermedBlockMode m r).PosSemidef := posSemidef_blockPad hInner.posSemidef
  have hMem : intermedBlockMode m r ∈ singConeSet m r :=
    hAll (intermedBlockMode m r) hPos hMax.2.2
  have hRk : (intermedBlockMode m r).rank = m + 1 := hMax.1.2
  have hLeM : (intermedBlockMode m r).rank ≤ m := hMem.2
  omega

/-- Explicit $2 \times 2$ complex upper-triangular Cholesky factor with entry $1 + i$. -/
def cholTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then ((i.val + 1 : ℕ) : ℂ) else if i < j then 1 + Complex.I else 0

/-- Explicit non-diagonal $2 \times 2$ positive-definite Hermitian Gram matrix $H_2 = B_2^* B_2$. -/
noncomputable def gramTwo : Matrix (Fin 2) (Fin 2) ℂ := cholTwo.conjTranspose * cholTwo

/-- Explicit $3 \times 3$ singular Hermitian rank-$2$ mode $\mathrm{diag}(H_2, 0)$ of corank $1$. -/
noncomputable def singModeThree : Matrix (Fin 3) (Fin 3) ℂ :=
  blockPadHerm (m := 2) (r := 3) gramTwo

/-- First closed low-rank ground `ThetaLiftPacket` at $(m, r) = (2, 3)$ (corank $1$). -/
noncomputable def packetCorankOne : ThetaLiftPacket 2 3 :=
  canonicalPacket gramTwo (fun k ↦ ((k.val + 2 : ℕ) : ℂ) + ((k.val + 1 : ℕ) : ℂ) * Complex.I) 2

/-- First closed low-rank ground `SiegelFourierFamily` at $r = 3$ induced by `packetCorankOne`. -/
noncomputable def siegelCorankOne : SiegelFourierFamily 3 := thetaSiegel packetCorankOne

/-- Explicit $3 \times 3$ complex upper-triangular Cholesky factor with diagonal $(1, 2, 3)$. -/
def cholThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = j then ((i.val + 1 : ℕ) : ℂ)
    else if i < j then ((i.val + j.val : ℕ) : ℂ) + Complex.I else 0

/-- Explicit non-diagonal $3 \times 3$ positive-definite Hermitian Gram matrix $H_3 = B_3^* B_3$. -/
noncomputable def gramThree : Matrix (Fin 3) (Fin 3) ℂ := cholThree.conjTranspose * cholThree

/-- Second closed low-rank ground `ThetaLiftPacket` at $(m, r) = (3, 5)$ (corank $2$). -/
noncomputable def packetCorankTwo : ThetaLiftPacket 3 5 :=
  canonicalPacket gramThree (fun k ↦ ((k.val + 3 : ℕ) : ℂ) - ((k.val + 1 : ℕ) : ℂ) * Complex.I) 3

/-- Second closed low-rank ground `SiegelFourierFamily` at $r = 5$ induced by `packetCorankTwo`. -/
noncomputable def siegelCorankTwo : SiegelFourierFamily 5 := thetaSiegel packetCorankTwo

/-- Closed $5 \times 5$ singular positive-semidefinite mode of intermediate rank $4 > 3$. -/
def intermedModeFive : Matrix (Fin 5) (Fin 5) ℂ := intermedBlockMode 3 5

/-- Upper-triangularity and determinant $\det B_2 = 2$ of `cholTwo`. -/
theorem det_cholTwo : cholTwo.det = 2 ∧ cholTwo 0 1 = 1 + Complex.I := by
  have hTri : cholTwo.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    have hNe : i ≠ j := ne_of_gt hij
    have hNotLt : ¬ i < j := not_lt_of_gt hij
    simp only [cholTwo, Matrix.of_apply, hNe, hNotLt, ↓reduceIte]
  refine ⟨?_, by simp [cholTwo]⟩
  rw [Matrix.det_of_isUpperTriangular hTri, Fin.prod_univ_two]
  simp [cholTwo]
  norm_num

/-- Positive-definiteness, determinant $\det H_2 = 4$, and complex entry profile of `gramTwo`. -/
theorem posDef_gramTwo :
    gramTwo.PosDef ∧ gramTwo.det = 4 ∧ gramTwo 0 1 = 1 + Complex.I ∧ gramTwo 1 1 = 6 := by
  have hDetB : cholTwo.det = 2 := det_cholTwo.1
  have hPos : gramTwo.PosDef := posDef_gram_factor (hDetB ▸ two_ne_zero)
  have hDetG : gramTwo.det = 4 := by
    simp only [gramTwo, Matrix.det_mul, Matrix.det_conjTranspose, hDetB]
    norm_num
  have hEntry01 : gramTwo 0 1 = 1 + Complex.I := by
    simp [gramTwo, Matrix.mul_apply, Fin.sum_univ_two, cholTwo]
  have h01c : cholTwo 0 1 = 1 + Complex.I := det_cholTwo.2
  have h11c : cholTwo 1 1 = 2 := by
    simp [cholTwo]
    norm_num
  have hEntry11 : gramTwo 1 1 = 6 := by
    rw [gramTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, h01c, h11c]
    simp only [Complex.star_def, map_add, map_one, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  exact ⟨hPos, hDetG, hEntry01, hEntry11⟩

/-- Ground verification that `singModeThree` is a singular $3 \times 3$ Hermitian mode. -/
theorem isSingHerm_singModeThree : IsSingHerm singModeThree :=
  (maxStratum_blockPad (by decide : 2 ≤ 2) (by decide : 2 < 3) posDef_gramTwo.1).2.2

/-- Rank, corank, and complex entry profile of `singModeThree`. -/
theorem singModeThree_profile :
    singModeThree.PosSemidef ∧ singModeThree.rank = 2 ∧
      hermCorank singModeThree = 1 ∧ singModeThree 0 1 = 1 + Complex.I := by
  have hMax := maxStratum_blockPad (by decide : 2 ≤ 2) (by decide : 2 < 3) posDef_gramTwo.1
  have h01 : singModeThree 0 1 = gramTwo 0 1 := by simp [singModeThree, blockPadHerm]
  exact ⟨hMax.1.1, hMax.1.2, hMax.2.1, h01.trans posDef_gramTwo.2.2.1⟩

/-- Ground admissibility of `packetCorankOne` at $(m, r) = (2, 3)$. -/
theorem isAdmTheta_corankOne : IsAdmissibleTheta packetCorankOne := by
  refine (isAdmTheta_canonical (by decide : 2 ≤ 3) posDef_gramTwo.1 ?_ (by decide : 1 ≤ 2)).1
  intro k hZero
  have hIm : (((k.val + 2 : ℕ) : ℂ) + ((k.val + 1 : ℕ) : ℂ) * Complex.I).im = 0 := by
    rw [hZero, Complex.zero_im]
  simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.natCast_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at hIm
  linarith [show (0 : ℝ) < (k.val + 1 : ℕ) from Nat.cast_pos.mpr (Nat.succ_pos k.val)]

/-- Explicit verification of all structure fields of `packetCorankOne`. -/
theorem packetCorankOne_fields :
    packetCorankOne.gram = gramTwo ∧ packetCorankOne.leviPower = 2 ∧
      packetCorankOne.orbitWeight 2 = 4 + 3 * Complex.I ∧
      thetaMode packetCorankOne 2 = singModeThree := by
  have hCan := isAdmTheta_canonical (r := 3) (by decide : 2 ≤ 3) posDef_gramTwo.1
    (fun k ↦ (isAdmTheta_corankOne.2.2 k).2) (by decide : 1 ≤ 2)
  refine ⟨rfl, rfl, ?_, hCan.2⟩
  change (((2 : ℕ) + 2 : ℕ) : ℂ) + (((2 : ℕ) + 1 : ℕ) : ℂ) * Complex.I = 4 + 3 * Complex.I
  norm_num

/-- Ground admissibility of `siegelCorankOne`. -/
theorem isAdmissible_corankOne : IsAdmissibleSiegel siegelCorankOne :=
  isAdmissible_thetaSiegel posDef_gramTwo.1.posSemidef (by decide : 1 ≤ 2)

/-- Ground Howe singularity of rank $\le 2$ for `siegelCorankOne` on $U(3, 3)$. -/
theorem isHoweSing_corankOne : IsHoweSingular 2 siegelCorankOne :=
  isHoweSing_thetaSiegel posDef_gramTwo.1.posSemidef (by decide : 1 ≤ 2)

/-- Ground attainment of maximal singular rank $2$ by `siegelCorankOne`. -/
theorem attainsMaxRank_corankOne : AttainsMaxRank 2 siegelCorankOne :=
  attainsMaxRank_thetaSiegel isAdmTheta_corankOne

/-- Explicit Fourier and Levi profile of `siegelCorankOne`. -/
theorem siegelCorankOne_profile :
    siegelCorankOne.coeff singModeThree = 4 + 3 * Complex.I ∧
      siegelCorankOne.coeff 1 = 0 ∧
      siegelCorankOne.leviScale ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 64 ∧
      siegelCorankOne.coeff ≠ siegelCorankOne.leviScale := by
  have hCoeffTop : siegelCorankOne.coeff singModeThree = 4 + 3 * Complex.I := by
    rw [← packetCorankOne_fields.2.2.2]
    exact (thetaCoeff_thetaMode isAdmTheta_corankOne 2).trans packetCorankOne_fields.2.2.1
  have hDich := attainsMaxRank_dichotomy (by decide : 2 ≤ 2) (by decide : 2 < 3)
    attainsMaxRank_corankOne
  have hScale : siegelCorankOne.leviScale ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 64 := by
    change ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det ^ 2 = 64
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  exact ⟨hCoeffTop, hDich.1 1 ⟨Matrix.isHermitian_one, by simp⟩, hScale, hDich.2.2⟩

/-- Upper-triangularity and determinant $\det B_3 = 6$ of `cholThree`. -/
theorem det_cholThree : cholThree.det = 6 ∧ cholThree 1 2 = 3 + Complex.I := by
  have hTri : cholThree.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij
    have hNe : i ≠ j := ne_of_gt hij
    have hNotLt : ¬ i < j := not_lt_of_gt hij
    simp only [cholThree, Matrix.of_apply, hNe, hNotLt, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular hTri, Fin.prod_univ_three]
    simp [cholThree]
    norm_num
  · simp [cholThree]
    norm_num

/-- Ground verification that `gramThree` is a nonsingular $3 \times 3$ Hermitian matrix. -/
theorem isNonsingHerm_gramThree : IsNonsingHerm gramThree := by
  have hPos : gramThree.PosDef := posDef_gram_factor (det_cholThree.1 ▸ by norm_num)
  exact ⟨hPos.isHermitian, (Matrix.isUnit_iff_isUnit_det gramThree).mp hPos.isUnit⟩

/-- Positive-definiteness, determinant $\det H_3 = 36$, full rank $3$, and off-diagonal entry of
`gramThree`. -/
theorem posDef_gramThree :
    gramThree.PosDef ∧ gramThree.det = 36 ∧
      gramThree.rank = 3 ∧ gramThree 0 2 = 2 + Complex.I := by
  have hDetB : cholThree.det = 6 := det_cholThree.1
  have hPos : gramThree.PosDef := posDef_gram_factor (hDetB ▸ by norm_num)
  have hDetG : gramThree.det = 36 := by
    simp only [gramThree, Matrix.det_mul, Matrix.det_conjTranspose, hDetB]
    norm_num
  have hEntry : gramThree 0 2 = 2 + Complex.I := by
    simp [gramThree, Matrix.mul_apply, Fin.sum_univ_three, cholThree]
  exact ⟨hPos, hDetG, rank_eq_of_isUnit_det isNonsingHerm_gramThree.2, hEntry⟩

/-- Ground admissibility of `packetCorankTwo` at $(m, r) = (3, 5)$ (corank $2$). -/
theorem isAdmTheta_corankTwo : IsAdmissibleTheta packetCorankTwo := by
  refine (isAdmTheta_canonical (by decide : 3 ≤ 5) posDef_gramThree.1 ?_ (by decide : 1 ≤ 3)).1
  intro k hZero
  have hIm : (((k.val + 3 : ℕ) : ℂ) - ((k.val + 1 : ℕ) : ℂ) * Complex.I).im = 0 := by
    rw [hZero, Complex.zero_im]
  simp only [Complex.sub_im, Complex.natCast_im, Complex.mul_im, Complex.natCast_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_sub] at hIm
  linarith [show (0 : ℝ) < (k.val + 1 : ℕ) from Nat.cast_pos.mpr (Nat.succ_pos k.val)]

/-- Explicit verification of all structure fields of `packetCorankTwo`. -/
theorem packetCorankTwo_fields :
    packetCorankTwo.gram = gramThree ∧ packetCorankTwo.leviPower = 3 ∧
      packetCorankTwo.orbitWeight 3 = 6 - 4 * Complex.I ∧
      (thetaMode packetCorankTwo 3).rank = 3 := by
  refine ⟨rfl, rfl, ?_, (isAdmTheta_corankTwo.2.2 3).1⟩
  change (((3 : ℕ) + 3 : ℕ) : ℂ) - (((3 : ℕ) + 1 : ℕ) : ℂ) * Complex.I = 6 - 4 * Complex.I
  norm_num

/-- Ground admissibility of `siegelCorankTwo`. -/
theorem isAdmissible_corankTwo : IsAdmissibleSiegel siegelCorankTwo :=
  isAdmissible_thetaSiegel posDef_gramThree.1.posSemidef (by decide : 1 ≤ 3)

/-- Ground Howe singularity of rank $\le 3$ for `siegelCorankTwo` on $U(5, 5)$. -/
theorem isHoweSing_corankTwo : IsHoweSingular 3 siegelCorankTwo :=
  isHoweSing_thetaSiegel posDef_gramThree.1.posSemidef (by decide : 1 ≤ 3)

/-- Ground attainment of maximal singular rank $3$ by `siegelCorankTwo`. -/
theorem attainsMaxRank_corankTwo : AttainsMaxRank 3 siegelCorankTwo :=
  attainsMaxRank_thetaSiegel isAdmTheta_corankTwo

/-- Explicit Fourier and Levi profile of `siegelCorankTwo`. -/
theorem siegelCorankTwo_profile :
    siegelCorankTwo.coeff (thetaMode packetCorankTwo 3) = 6 - 4 * Complex.I ∧
      siegelCorankTwo.coeff 1 = 0 ∧
      siegelCorankTwo.leviScale ((2 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) = 32768 ∧
      siegelCorankTwo.coeff ≠ siegelCorankTwo.leviScale := by
  have hCoeffTop : siegelCorankTwo.coeff (thetaMode packetCorankTwo 3) = 6 - 4 * Complex.I :=
    (thetaCoeff_thetaMode isAdmTheta_corankTwo 3).trans packetCorankTwo_fields.2.2.1
  have hDich := attainsMaxRank_dichotomy (by decide : 2 ≤ 3) (by decide : 3 < 5)
    attainsMaxRank_corankTwo
  have hScale : siegelCorankTwo.leviScale ((2 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)) = 32768 := by
    change ((2 : ℂ) • (1 : Matrix (Fin 5) (Fin 5) ℂ)).det ^ 3 = 32768
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    norm_num
  exact ⟨hCoeffTop, hDich.1 1 ⟨Matrix.isHermitian_one, by simp⟩, hScale, hDich.2.2⟩

/-- Ground verification that `intermedModeFive` is a singular $5 \times 5$ Hermitian matrix. -/
theorem isSingHerm_intermedFive : IsSingHerm intermedModeFive :=
  (sharp_intermed_vanish (by decide : 2 ≤ 3) (by decide : 3 + 1 < 5)
    isHoweSing_corankTwo packetCorankTwo).1

/-- Ground verification of intermediate singular rank $4$ vanishing on $U(5, 5)$. -/
theorem intermedModeFive_vanish :
    intermedModeFive.rank = 4 ∧ hermCorank intermedModeFive = 1 ∧
      siegelCorankTwo.coeff intermedModeFive = 0 ∧
      thetaCoeff packetCorankTwo intermedModeFive = 0 := by
  have hSharp := sharp_intermed_vanish (by decide : 2 ≤ 3) (by decide : 3 + 1 < 5)
    isHoweSing_corankTwo packetCorankTwo
  have hCor : hermCorank intermedModeFive = 1 := by rw [hermCorank, intermedModeFive, hSharp.2.1]
  exact ⟨hSharp.2.1, hCor, hSharp.2.2.1, hSharp.2.2.2⟩

end RepresentationTheory.RealReductive.SingularRankTheta
