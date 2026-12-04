module

public import PaperLib.RepresentationTheory.Padic.LocalRankinSelberg.LocalFunctionalEquation
public import PaperLib.RepresentationTheory.Padic.LocalRankinSelberg.RankinSelbergIdeal
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.LocalSchwartzSubspaces

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Local $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin--Selberg Theory (JPSS 1983)

Primary entry module assembling the four structural theorems of the Jacquet--Piatetski-Shapiro--
Shalika (1983) local Rankin--Selberg theory over a non-Archimedean local field $F$, together with
unconditional instantiated sanity and non-vacuity witnesses over $\mathbb{Q}_p$ and $\mathbb{Q}_2$,
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Torus asymptotic gauge & Mellin rationality bridge**
   (`jpss_torus_asymptotic_ideal_convergence`): any finite family of `TorusFiniteTerm F n`
   ($n \ge 1$) spans a `JPSSIntegralFamily` whose unique normalized Euler polynomial divides
   `finsetTorusTermDenomPoly`, while each torus Mellin integral converges absolutely in its right
   half-plane to `evalRatFunc (torusTermMellinRatFunc hn T) (q^{-s})`.
2. **Kirillov unit theorem for `jpssUnequalRankIntegral`**
   (`exists_kirillovTestWhittaker_jpssUnequalRankIntegral_eq_one`): explicit compactly supported
   Kirillov test Whittaker function $W_1$ on $\mathrm{GL}_n(F)$ ($n \ge 2$) achieving
   $\Psi(s, W_1, W_2) = 1$ identically for all $s \in \mathbb{C}$ on
   $\mathrm{GL}_n(F) \times \mathrm{GL}_{n-1}(F)$.
3. **Unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ factorization & local functional equation**
   (`unramifiedFractionalIdeal_eq_prod_tate`, `unramified_gl_rankinSelberg_complete`,
   `jpss_local_fe_epsilon_and_eval`): exact identification of the unramified fractional ideal with
   the $nm$-fold product of Tate fractional ideals, degree-$nm$ Euler factor matching
   `CasselmanShalika.rankinSelbergEulerFactor`, local functional equation, and monomial
   $\varepsilon$-factor evaluation.
4. **Explicit $\mathrm{GL}_1 \times \mathrm{GL}_1$, $\mathrm{GL}_2 \times \mathrm{GL}_1$, and
   $\mathrm{GL}_2 \times \mathrm{GL}_2$ classification & concrete $\mathbb{Q}_p$/$\mathbb{Q}_2$
   witnesses** (`steinbergGL2_holomorphic_rightHalfPlane`, `jpss_complete_witness_padic`,
   `jpss_kirillov_witness_padic`, `jpss_complete_witness_padic_two`).
-/

public section

open Filter Matrix MeasureTheory Polynomial Topology ValuativeRel
open ValueDistribution (evalRatFunc evalRatFunc_def evalRatFunc_zero evalRatFunc_one
  evalRatFunc_algebraMap)
open scoped ENNReal NNReal NNRat Pointwise

namespace PaperLib.LocalRankinSelberg

universe u

/-! ### Section 1: Torus asymptotic gauge, Mellin convergence, and fractional-ideal bridge -/

section TorusAsymptoticBridge

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Unified Torus Asymptotic Ideal & Convergence Theorem**: for any finite set
$S$ of torus finite-function terms on $\mathrm{GL}_n(F)$ ($n \ge 1$):
1. The generated `JPSSIntegralFamily` `torusTermsJPSSFamily hn S` contains $1$ and has
   normalized Euler polynomial dividing `finsetTorusTermDenomPoly hn S`.
2. Every $T \in S$ lies in the fractional ideal and, for $\mathrm{Re}(s) > T.\mathrm{abscissa}$,
   its factorized torus Mellin integral converges absolutely to
   `evalRatFunc (T.torusMellinRatFunc hn) (q^{-s})`. -/
theorem jpss_torus_asymptotic_ideal_convergence [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    {n : ℕ} (hn : 1 ≤ n) (S : Finset (TorusFiniteTerm F n)) :
    (1 : RatFunc ℂ) ∈ (torusTermsJPSSFamily hn S).integrals ∧
    (torusTermsJPSSFamily hn S).eulerPoly.eval 0 = 1 ∧
    (torusTermsJPSSFamily hn S).eulerPoly ∣ finsetTorusTermDenomPoly hn S ∧
    ∀ T ∈ S, ∀ s : ℂ, T.abscissa < s.re →
      torusMellinIntegralTerm T s =
        evalRatFunc (T.torusMellinRatFunc hn) ((Nat.card 𝓀[F] : ℂ) ^ (-s)) := by
  refine ⟨(torusTermsJPSSFamily hn S).one_mem,
    (torusTermsJPSSFamily hn S).eval_zero_eulerPoly,
    by rw [eulerPoly_torusTermsJPSSFamily]
       exact normalizedEulerPoly_torusTermsFractionalIdeal_dvd hn S,
    fun T _ s hs ↦ (torusMellin_term_converges_and_rational hn T hs).2.2⟩

end TorusAsymptoticBridge

/-! ### Section 2: Kirillov unit theorem for `jpssUnequalRankIntegral` -/

section KirillovBridge

/-- **Kirillov Unit Theorem for `jpssUnequalRankIntegral` ($\mathrm{GL}_n \times \mathrm{GL}_{n-1}$,
$n \ge 2$)**: given any smooth unitary character $\psi$, any $(N_{n-1}, \psi^{-1})$-equivariant
smooth Whittaker function $W_2$ with $W_2(1) \neq 0$, and an admissible quotient measure $\mu$,
there exist compact open subgroups $K_n \le \mathrm{GL}_n(\mathcal{O}_F)$ and
$K' \le \mathrm{GL}_{n-1}(\mathcal{O}_F)$ and a genuinely smooth $(N_n, \psi)$-Whittaker function
$W_1$ on $\mathrm{GL}_n(F)$ supported on $N_n(F) \cdot K_n$ such that
`jpssUnequalRankIntegral F (by omega) μ W₁ W₂ s = 1` identically for all $s \in \mathbb{C}$. -/
theorem exists_kirillovTestWhittaker_jpssUnequalRankIntegral_eq_one
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : 2 ≤ n)
    {ψ : AddChar F ℂ} (hψ : ZelevinskyLanglands.IsSmoothUnitaryChar ψ)
    {W₂ : GL (Fin (n - 1)) F → ℂ}
    (hW₂_L : ∀ (u : AutomorphicForm.maxUnipotentSubgroup F (n - 1)) (h : GL (Fin (n - 1)) F),
      W₂ ((u : GL (Fin (n - 1)) F) * h) =
        (PaperLib.ZelevinskyLanglands.genericUnipotentChar F (n - 1) ψ u)⁻¹ * W₂ h)
    (hW₂_R : ∃ K : OpenSubgroup (GL (Fin (n - 1)) F), IsCompact (K : Set (GL (Fin (n - 1)) F)) ∧
      ∀ k ∈ K, ∀ h : GL (Fin (n - 1)) F, W₂ (h * k) = W₂ h)
    (hW₂_one : W₂ 1 ≠ 0)
    [MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1)))]
    (μ : Measure (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup F (n - 1))))
    (hμ_open : ∀ K' : OpenSubgroup (GL (Fin (n - 1)) F),
      IsCompact (K' : Set (GL (Fin (n - 1)) F)) →
      let S := Quotient.mk (QuotientGroup.rightRel
        (AutomorphicForm.maxUnipotentSubgroup F (n - 1))) '' (K' : Set (GL (Fin (n - 1)) F))
      MeasurableSet S ∧ 0 < μ S ∧ μ S < ⊤) :
    ∃ (K_n : OpenSubgroup (GL (Fin n) F)) (K' : OpenSubgroup (GL (Fin (n - 1)) F))
      (W₁ : GL (Fin n) F → ℂ),
      IsCompact (K_n : Set (GL (Fin n) F)) ∧
      K_n.toSubgroup ≤ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F n ∧
      IsCompact (K' : Set (GL (Fin (n - 1)) F)) ∧
      K'.toSubgroup ≤ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup F (n - 1) ∧
      IsSmoothWhittaker F n ψ W₁ ∧
      (∀ g : GL (Fin n) F, W₁ g ≠ 0 →
        ∃ (u : AutomorphicForm.maxUnipotentSubgroup F n) (k : K_n),
          g = (u : GL (Fin n) F) * k.1) ∧
      ∀ s : ℂ, jpssUnequalRankIntegral F (by omega : n - 1 < n) μ W₁ W₂ s = 1 := by
  obtain ⟨K_n, K', W₁, hK_nc, hK_n, hK'c, hK', hW₁_sm, hW₁_supp, hInt⟩ :=
    exists_kirillovTestWhittaker_jpss_eq_one hn hψ hW₂_L hW₂_R hW₂_one μ hμ_open
  refine ⟨K_n, K', W₁, hK_nc, hK_n, hK'c, hK', hW₁_sm, hW₁_supp, fun s ↦ ?_⟩
  have hfun : jpssUnequalRankIntegrand F (j := 0) (by omega) W₁ W₂ s 0 =
      fun h ↦ W₁ (CasselmanShalika.embedUpperLeft (by omega : n - 1 ≤ n) h) * W₂ h *
        (PaperLib.ZelevinskyLanglands.nuComplexChar F (n - 1) (s - 1 / 2) h : ℂ) := by
    ext h
    rw [jpssUnequalRankIntegrand_zero]
    have hsub : ((n - (n - 1) : ℕ) : ℂ) = 1 := by
      have : n - (n - 1) = 1 := by omega
      exact_mod_cast this
    rw [hsub]
  rw [jpssUnequalRankIntegral_def, hfun]
  exact hInt s

end KirillovBridge

/-! ### Section 3: Unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ ideal factorization & local FE -/

section UnramifiedAndFEBridge

/-- **Evaluated JPSS Local Functional Equation & Monomial $\varepsilon$-Factor**:
under `SatisfiesLocalFunctionalEquation` for $q > 0$, the local $\varepsilon$-factor is a unique
nonzero monomial $c X^f \in \mathbb{C}[X, X^{-1}]^\times$ whose evaluation at $X = q^{-s}$ is
$c \cdot (q^{-s})^f$ for every $s \in \mathbb{C}$. -/
theorem jpss_local_fe_epsilon_and_eval {q : ℝ} (hq : 0 < q)
    {I I_dual : LaurentFractionalIdeal} {sign : ℂ} {γ : RatFunc ℂ}
    (hFE : SatisfiesLocalFunctionalEquation (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne')
      I I_dual sign γ) :
    ∃! cf : ℂˣ × ℤ,
      jpssEpsilonRatFunc (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') I I_dual γ =
        RatFunc.C (cf.1 : ℂ) * (RatFunc.X : RatFunc ℂ) ^ cf.2 ∧
      ∀ s : ℂ,
        evalRatFunc (jpssEpsilonRatFunc (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') I I_dual γ)
            ((q : ℂ) ^ (-s)) = (cf.1 : ℂ) * ((q : ℂ) ^ (-s)) ^ cf.2 := by
  obtain ⟨cf, hcf, huniq⟩ := existsUnique_monomial_jpssEpsilonRatFunc hFE
  refine ⟨cf, ⟨hcf, fun s ↦ evalRatFunc_jpssEpsilonRatFunc hq hcf s⟩,
    fun cf' hcf' ↦ huniq cf' hcf'.1⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ fractional ideal coincides identically with
the $nm$-fold product of pairwise Tate fractional ideals. -/
theorem unramifiedFractionalIdeal_eq_prod_tate {n m : ℕ}
    (α : Fin n → SmoothMulChar F) (β : Fin m → SmoothMulChar F)
    (hα : ∀ i, (α i).IsUnramified) (hβ : ∀ j, (β j).IsUnramified) :
    let e : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
    unramifiedFractionalIdeal (fun i ↦ (α i).frobParam) (fun j ↦ (β j).frobParam) =
      prodFractionalIdeal
        ((List.finRange (n * m)).map
          fun k ↦ tateFractionalIdeal ((α (e k).1).mul (β (e k).2))) := by
  intro e
  rw [eq_iff_normalizedEulerPoly_eq, normalizedEulerPoly_unramifiedFractionalIdeal,
    normalizedEulerPoly_prodFractionalIdeal, List.map_map]
  have hprod :
      ((List.finRange (n * m)).map
          (normalizedEulerPoly ∘
            fun k ↦ tateFractionalIdeal ((α (e k).1).mul (β (e k).2)))).prod =
        ∏ k : Fin (n * m),
          normalizedEulerPoly (tateFractionalIdeal ((α (e k).1).mul (β (e k).2))) :=
    (Fin.prod_univ_def _).symm
  rw [hprod]
  have hreidx :
      (∏ k : Fin (n * m),
          normalizedEulerPoly (tateFractionalIdeal ((α (e k).1).mul (β (e k).2)))) =
        ∏ i : Fin n, ∏ j : Fin m,
          normalizedEulerPoly (tateFractionalIdeal ((α i).mul (β j))) := by
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv e _
      (fun p ↦ normalizedEulerPoly (tateFractionalIdeal ((α p.1).mul (β p.2)))) (fun _ ↦ rfl)
  rw [hreidx, unramifiedEulerPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [normalizedEulerPoly_tateFractionalIdeal_of_isUnramified ((hα i).mul (hβ j)),
    (hα i).frobParam_mul (hβ j), Units.val_mul]

/-- **Complete Unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin--Selberg Theorem**:
for unramified characters $\alpha_1, \dots, \alpha_n$ and $\beta_1, \dots, \beta_m$:
1. The unramified fractional ideal has Euler polynomial of exact degree $n m$ and local
   $L$-factor matching `CasselmanShalika.rankinSelbergEulerFactor`.
2. It satisfies the JPSS local functional equation against the contragredient unramified ideal
   with $\gamma$-factor $\prod_{i,j} \gamma_{\mathrm{Tate}}(F, \alpha_i \beta_j, c)$ and
   explicit monomial $\varepsilon$-factor. -/
theorem unramified_gl_rankinSelberg_complete {n m : ℕ}
    (α : Fin n → SmoothMulChar F) (β : Fin m → SmoothMulChar F)
    (hα : ∀ i, (α i).IsUnramified) (hβ : ∀ j, (β j).IsUnramified) (c : ℤ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
    let I := unramifiedFractionalIdeal (fun i ↦ (α i).frobParam) (fun j ↦ (β j).frobParam)
    let I_dual := unramifiedFractionalIdeal (fun i ↦ (α i).inv.frobParam)
      (fun j ↦ (β j).inv.frobParam)
    let γ := ∏ i : Fin n, ∏ j : Fin m, tateGammaRatFunc F ((α i).mul (β j)) c
    (normalizedEulerPoly I).natDegree = n * m ∧
    (∀ s : ℂ, localLFactor (Nat.card 𝓀[F] : ℝ) I s =
      CasselmanShalika.rankinSelbergEulerFactor F
        (fun i ↦ (α i).frobParam) (fun j ↦ (β j).frobParam) s) ∧
    SatisfiesLocalFunctionalEquation q hq I I_dual 1 γ ∧
    jpssEpsilonRatFunc q hq I I_dual γ =
      ∏ i : Fin n, ∏ j : Fin m, (RatFunc.C (((((α i).mul (β j)).frobParam : ℂ) * q) ^ (-c)) *
        (RatFunc.X : RatFunc ℂ) ^ (-c)) := by
  intro q hq I I_dual γ
  have hfe := unramified_gl_prod_functionalEquation α β hα hβ c
  have hI : I = prodFractionalIdeal
      ((List.finRange (n * m)).map fun k ↦
        tateFractionalIdeal ((α (finProdFinEquiv.symm k).1).mul (β (finProdFinEquiv.symm k).2))) :=
    unramifiedFractionalIdeal_eq_prod_tate α β hα hβ
  have hI_dual : I_dual = prodFractionalIdeal
      ((List.finRange (n * m)).map fun k ↦
        tateFractionalIdeal
          ((α (finProdFinEquiv.symm k).1).mul (β (finProdFinEquiv.symm k).2)).inv) := by
    have h1 := unramifiedFractionalIdeal_eq_prod_tate (fun i ↦ (α i).inv) (fun j ↦ (β j).inv)
      (fun i ↦ (hα i).inv) (fun j ↦ (hβ j).inv)
    refine h1.trans (congrArg prodFractionalIdeal (List.map_congr_left fun k _ ↦ ?_))
    set a := α (finProdFinEquiv.symm k).1
    set b := β (finProdFinEquiv.symm k).2
    have ha : a.IsUnramified := hα _
    have hb : b.IsUnramified := hβ _
    rw [eq_iff_normalizedEulerPoly_eq,
      normalizedEulerPoly_tateFractionalIdeal_of_isUnramified (ha.inv.mul hb.inv),
      normalizedEulerPoly_tateFractionalIdeal_of_isUnramified (ha.mul hb).inv]
    have hϖ := SmoothMulChar.normalizedValuation_uniformizer F
    have hf : ((a.inv.mul b.inv).frobParam : ℂ) = (((a.mul b).inv).frobParam : ℂ) := by
      rw [(ha.inv.mul hb.inv).frobParam_eq_eval_of_uniformizer hϖ,
        (ha.mul hb).inv.frobParam_eq_eval_of_uniformizer hϖ]
      simp only [SmoothMulChar.eval_mul_char, SmoothMulChar.eval_inv_char, mul_inv]
    rw [hf]
  refine ⟨?_, fun s ↦ localLFactor_unramifiedFractionalIdeal F _ _ s, ?_, ?_⟩
  · rw [show I = unramifiedFractionalIdeal _ _ from rfl,
      normalizedEulerPoly_unramifiedFractionalIdeal]
    exact natDegree_unramifiedEulerPoly _ _
  · rw [hI, hI_dual]; exact hfe.1
  · rw [hI, hI_dual]; exact hfe.2

end UnramifiedAndFEBridge

/-! ### Section 4: Tempered holomorphy for $\mathrm{St}_2 \times \mathrm{St}_2$ -/

section SteinbergHolomorphy

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Holomorphy of $L(s, \mathrm{St}_2 \times \mathrm{St}_2)$ on $\mathrm{Re}(s) > 0$**:
every root $\rho$ of the canonical unitary Euler polynomial
$P_{\mathrm{St}_2 \times \mathrm{St}_2}(X) = (1 - X)(1 - q^{-1} X)$ satisfies $\|\rho\| \ge 1$
(specifically $\rho \in \{1, q\}$), so $P_{\mathrm{St}_2 \times \mathrm{St}_2}(q^{-s}) \neq 0$
and $L(s, \mathrm{St}_2 \times \mathrm{St}_2) \neq 0$ for all $\mathrm{Re}(s) > 0$ (while $s = 0$
is a simple pole at $X = 1$). -/
theorem steinbergGL2_holomorphic_rightHalfPlane {s : ℂ} (hs : 0 < s.re) :
    (normalizedEulerPoly (steinbergGL2FractionalIdeal F)).eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 ∧
      localLFactor (Nat.card 𝓀[F] : ℝ) (steinbergGL2FractionalIdeal F) s ≠ 0 := by
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := lt_trans zero_lt_one hq_gt
  have hroots : ∀ ρ : ℂ,
      (normalizedEulerPoly (steinbergGL2FractionalIdeal F)).eval ρ = 0 → 1 ≤ ‖ρ‖ := by
    intro ρ hρ
    rw [normalizedEulerPoly_steinbergGL2FractionalIdeal, steinbergGL2EulerPoly_def,
      Polynomial.eval_mul, mul_eq_zero] at hρ
    rcases hρ with h1 | h2
    · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at h1
      rw [(sub_eq_zero.mp h1).symm, norm_one]
    · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Complex.ofReal_natCast] at h2
      have hmul : ‖((Nat.card 𝓀[F] : ℂ)⁻¹)‖ * ‖ρ‖ = 1 := by
        rw [← norm_mul, (sub_eq_zero.mp h2).symm, norm_one]
      have hnorm : ‖((Nat.card 𝓀[F] : ℂ)⁻¹)‖ = (Nat.card 𝓀[F] : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      rw [hnorm, inv_mul_eq_one₀ hq_pos.ne'] at hmul
      linarith
  have hne := eval_normalizedEulerPoly_ne_zero_of_roots_ge_one hq_gt
    (steinbergGL2FractionalIdeal F) hroots hs
  exact ⟨by simpa using hne, by rw [localLFactor_def]; exact inv_ne_zero (by simpa using hne)⟩

end SteinbergHolomorphy

/-! ### Section 5: Instantiated Non-Vacuity Witnesses on $\mathbb{Q}_p$ and $\mathbb{Q}_2$ -/

section PadicWitnesses

/-- **Complete Instantiated Sanity Witness over $\mathbb{Q}_p$ (every prime $p$)**:
verifies non-vacuously under standard Lean axioms:
1. Tate $\mathrm{GL}_1 \times \mathrm{GL}_1$ trivial character:
   $L(s, 1 \times 1) = (1 - p^{-s})^{-1}$, local functional equation holds with $\varepsilon = 1$.
2. Jacquet--Langlands $\mathrm{GL}_2 \times \mathrm{GL}_1$: principal series Euler polynomial has
   degree $2$, twisted Steinberg has degree $1$, and supercuspidal has degree $0$.
3. $\mathrm{GL}_2 \times \mathrm{GL}_2$: unramified principal series has degree $4$, whereas the
   canonical unitary Steinberg $\mathrm{St}_2 \times \mathrm{St}_2$ has degree $2$, exact $L$-factor
   $L(s, \mathrm{St}_2 \times \mathrm{St}_2) = (1 - p^{-s})^{-1}(1 - p^{-(s+1)})^{-1}$ (pole at
   $s = 0$, holomorphic for $\mathrm{Re}(s) > 0$), distinct fractional ideal, and its
   $|\det|^{1/2}$-normalized shift satisfies $L(s, I_{\mathrm{St}_2^{\mathrm{tw}}}) =
   (1 - p^{-(s+1)})^{-1}(1 - p^{-(s+2)})^{-1}$.
4. Supercuspidal pole characterization at $s = 0$ on genuine `SupercuspidalCentralRep ℚ_[p]`
   realizations (`ρ₁` self-dual with pole vs. non-dual `(ρ₁, ρ₂)` without pole). -/
theorem jpss_complete_witness_padic (p : ℕ) [Fact p.Prime] :
    let _ : MeasurableSpace ℚ_[p]ˣ := borel ℚ_[p]ˣ
    have : BorelSpace ℚ_[p]ˣ := ⟨rfl⟩
    let q : ℂ := (Nat.card 𝓀[ℚ_[p]] : ℂ)
    let hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[ℚ_[p]])).ne'
    let χ : SmoothMulChar ℚ_[p] := SmoothMulChar.one ℚ_[p]
    let χ₂ : SmoothMulChar ℚ_[p] := SmoothMulChar.unramifiedOfVal ℚ_[p] (Units.mk0 2 two_ne_zero)
    let ρ₁ := gl1SupercuspidalRep χ
    let ρ₂ := gl1SupercuspidalRep χ₂
    (∀ s : ℂ, localLFactor (Nat.card 𝓀[ℚ_[p]] : ℝ) (tateGL1xGL1FractionalIdeal χ χ) s =
        (1 - (p : ℂ) ^ (-s))⁻¹) ∧
    SatisfiesLocalFunctionalEquation q hq (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv) 1
      (tateGammaRatFunc ℚ_[p] χ 0) ∧
    jpssEpsilonRatFunc q hq (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv)
      (tateGammaRatFunc ℚ_[p] χ 0) = 1 ∧
    (normalizedEulerPoly (principalSeriesGL2xGL1FractionalIdeal χ χ χ)).natDegree = 2 ∧
    (normalizedEulerPoly (steinbergGL2xGL1FractionalIdeal χ χ)).natDegree = 1 ∧
    (normalizedEulerPoly (supercuspidalGL2xGL1FractionalIdeal ℚ_[p] χ)).natDegree = 0 ∧
    (∀ α β : Fin 2 → ℂˣ,
      (unramifiedEulerPoly α β).natDegree = 4 ∧
      (steinbergGL2EulerPoly (Nat.card 𝓀[ℚ_[p]] : ℝ)).natDegree = 2 ∧
      unramifiedFractionalIdeal α β ≠ steinbergGL2FractionalIdeal ℚ_[p]) ∧
    (∀ s : ℂ, localLFactor (Nat.card 𝓀[ℚ_[p]] : ℝ) (steinbergGL2FractionalIdeal ℚ_[p]) s =
      (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - (p : ℂ) ^ (-(s + 1)))⁻¹) ∧
    (∀ s : ℂ, localLFactor (Nat.card 𝓀[ℚ_[p]] : ℝ) (twistedSteinbergGL2FractionalIdeal ℚ_[p]) s =
      (1 - (p : ℂ) ^ (-(s + 1)))⁻¹ * (1 - (p : ℂ) ^ (-(s + 2)))⁻¹) ∧
    (∀ s : ℂ, 0 < s.re →
      localLFactor (Nat.card 𝓀[ℚ_[p]] : ℝ) (steinbergGL2FractionalIdeal ℚ_[p]) s ≠ 0) ∧
    (normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₁ rfl)).eval (q ^ (-(0 : ℂ))) = 0 ∧
    (normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₂ rfl)).eval (q ^ (-(0 : ℂ))) ≠ 0 := by
  let _ : MeasurableSpace ℚ_[p]ˣ := borel ℚ_[p]ˣ
  have : BorelSpace ℚ_[p]ˣ := ⟨rfl⟩
  dsimp only
  let χ : SmoothMulChar ℚ_[p] := SmoothMulChar.one ℚ_[p]
  let χ₂ : SmoothMulChar ℚ_[p] := SmoothMulChar.unramifiedOfVal ℚ_[p] (Units.mk0 2 two_ne_zero)
  have hχ : χ.IsUnramified := SmoothMulChar.isUnramified_one
  have hcard : Nat.card 𝓀[ℚ_[p]] = p := by simp
  have hqC : (Nat.card 𝓀[ℚ_[p]] : ℂ) = (p : ℂ) := by exact_mod_cast hcard
  have hωu : (χ.mul χ).IsUnramified := hχ.mul hχ
  have hω1 : ((χ.mul χ).frobParam : ℂ) = 1 := by
    rw [hχ.frobParam_mul hχ, SmoothMulChar.frobParam_one, mul_one, Units.val_one]
  have hT := tateLocalFunctionalEquation hχ 0
  have h1inv : χ = χ.inv := by
    change (⟨1, _⟩ : SmoothMulChar ℚ_[p]) = ⟨1⁻¹, _⟩
    congr 1
  have h2ne : χ₂ ≠ χ.inv := fun heq ↦ by
    have hfr := congrArg (fun c : SmoothMulChar ℚ_[p] ↦ (c.frobParam : ℂ)) heq
    have h2v : (χ₂.frobParam : ℂ) = 2 := by
      simp [χ₂, SmoothMulChar.frobParam_unramifiedOfVal]
    have h1v : (χ.inv.frobParam : ℂ) = 1 := by
      rw [← h1inv]; simp [χ, SmoothMulChar.frobParam_one]
    rw [h2v, h1v] at hfr; norm_num at hfr
  have hSt1_deg : (normalizedEulerPoly (steinbergGL2xGL1FractionalIdeal χ χ)).natDegree = 1 := by
    rw [normalizedEulerPoly_steinbergGL2xGL1FractionalIdeal_of_isUnramified hωu, hω1, one_mul]
    have hne : ((Real.sqrt (Nat.card 𝓀[ℚ_[p]] : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (Finite.card_pos (α := 𝓀[ℚ_[p]])))).ne')
    have hd : (Polynomial.C ((Real.sqrt (Nat.card 𝓀[ℚ_[p]] : ℝ) : ℂ)⁻¹) *
        Polynomial.X : Polynomial ℂ).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X]
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt
      (by rw [Polynomial.natDegree_one, hd]; exact zero_lt_one), hd]
  refine ⟨fun s ↦ ?_, hT.2.1, by simpa using hT.2.2,
    natDegree_principalSeriesGL2xGL1FractionalIdeal hχ hχ hχ, hSt1_deg,
    by rw [normalizedEulerPoly_supercuspidalGL2xGL1FractionalIdeal]; simp,
    fun α β ↦ let h := steinbergGL2EulerPoly_ne_unlinkedPrincipalSeries ℚ_[p] α β
      ⟨h.1, h.2.1, h.2.2.2⟩,
    fun s ↦ by rw [localLFactor_steinbergGL2FractionalIdeal, hqC],
    fun s ↦ by rw [localLFactor_twistedSteinbergGL2FractionalIdeal, hqC],
    fun s hs ↦ (steinbergGL2_holomorphic_rightHalfPlane ℚ_[p] hs).2,
    (supercuspidal_pole_at_zero_iff (gl1SupercuspidalRep χ) (gl1SupercuspidalRep χ) rfl).mpr
      ((gl1SupercuspidalRep_smoothDual_equiv_iff χ χ).mpr h1inv),
    fun h0 ↦ h2ne ((gl1SupercuspidalRep_smoothDual_equiv_iff χ χ₂).mp
      ((supercuspidal_pole_at_zero_iff (gl1SupercuspidalRep χ) (gl1SupercuspidalRep χ₂) rfl).mp
        h0))⟩
  rw [localLFactor_tateGL1xGL1FractionalIdeal_of_isUnramified hωu, hω1, one_mul, hqC]

/-- **Instantiated Kirillov Test-Function Witness on $\mathrm{GL}_2(\mathbb{Q}_p) \times
\mathrm{GL}_1(\mathbb{Q}_p)$**: constructs an explicit smooth unitary additive character $\psi$
on $\mathbb{Q}_p$, the canonical pushed-forward Haar measure $\mu$ on
$N_1(\mathbb{Q}_p) \backslash \mathrm{GL}_1(\mathbb{Q}_p)$ (positive and finite on every compact
open image), a compact open congruence subgroup $K_2 \le \mathrm{GL}_2(\mathbb{Z}_p)$, and a
genuinely smooth $(N_2, \psi)$-Whittaker function $W_1$ on $\mathrm{GL}_2(\mathbb{Q}_p)$ supported
on $N_2(\mathbb{Q}_p) \cdot K_2$ whose unequal-rank JPSS integral against $W_2 \equiv 1$ equals
$1$ identically for all $s \in \mathbb{C}$. -/
theorem jpss_kirillov_witness_padic (p : ℕ) [Fact p.Prime] :
    let _ : MeasurableSpace ℚ_[p]ˣ := borel ℚ_[p]ˣ
    have : BorelSpace ℚ_[p]ˣ := ⟨rfl⟩
    let _ : MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1)) :=
      borel (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1))
    ∃ (ψ : AddChar ℚ_[p] ℂ) (μ : Measure (AutomorphicForm.RightCosetQuotient
        (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1)))
      (K₂ : OpenSubgroup (GL (Fin 2) ℚ_[p])) (W₁ : GL (Fin 2) ℚ_[p] → ℂ),
      ZelevinskyLanglands.IsSmoothUnitaryChar ψ ∧
      (∀ K' : OpenSubgroup (GL (Fin 1) ℚ_[p]),
        IsCompact (K' : Set (GL (Fin 1) ℚ_[p])) →
        let S := Quotient.mk (QuotientGroup.rightRel
          (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1)) '' (K' : Set (GL (Fin 1) ℚ_[p]))
        MeasurableSet S ∧ 0 < μ S ∧ μ S < ⊤) ∧
      IsCompact (K₂ : Set (GL (Fin 2) ℚ_[p])) ∧
      K₂.toSubgroup ≤ PaperLib.ZelevinskyLanglands.glIntCompactSubgroup ℚ_[p] 2 ∧
      IsSmoothWhittaker ℚ_[p] 2 ψ W₁ ∧
      (∀ g : GL (Fin 2) ℚ_[p], W₁ g ≠ 0 →
        ∃ (u : AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 2) (k : K₂),
          g = (u : GL (Fin 2) ℚ_[p]) * k.1) ∧
      ∀ s : ℂ, jpssUnequalRankIntegral ℚ_[p] (by omega : 1 < 2) μ W₁ (fun _ ↦ 1) s = 1 := by
  let _ : MeasurableSpace ℚ_[p]ˣ := borel ℚ_[p]ˣ
  have : BorelSpace ℚ_[p]ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (AutomorphicForm.RightCosetQuotient
    (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1)) :=
    borel (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1))
  have : BorelSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1)) := ⟨rfl⟩
  obtain ⟨ψ, hψ⟩ := ZelevinskyLanglands.exists_isSmoothUnitaryChar (F := ℚ_[p])
  have hmat_inv_mul : ∀ g : GL (Fin 1) ℚ_[p], g.val 0 0 * g.inv 0 0 = 1 := fun g ↦ by
    have h1 : (g.val * g.inv) 0 0 = 1 := by rw [g.val_inv]; rfl
    simpa [Matrix.mul_apply, Fintype.sum_unique] using h1
  let toGL1 : ℚ_[p]ˣ ≃ₜ GL (Fin 1) ℚ_[p] :=
    { toFun := fun x ↦ PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x)
      invFun := fun g ↦ Units.mk0 (g.val 0 0) (fun h0 ↦ by
        have h1 := hmat_inv_mul g; rw [h0, zero_mul] at h1; exact zero_ne_one h1)
      left_inv := fun x ↦ Units.ext (by simp [PaperLib.ZelevinskyLanglands.diagUnit_val])
      right_inv := fun g ↦ Units.ext (by
        ext i j; fin_cases i; fin_cases j; simp [PaperLib.ZelevinskyLanglands.diagUnit_val])
      continuous_toFun := Units.continuous_iff.mpr
        ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ by
            fin_cases i; fin_cases j; simpa [PaperLib.ZelevinskyLanglands.diagUnit_val] using
              Units.continuous_val,
         continuous_pi fun i ↦ continuous_pi fun j ↦ by
            fin_cases i; fin_cases j
            change Continuous fun x : ℚ_[p]ˣ ↦
              ((PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x))⁻¹).val 0 0
            have hinv : ∀ x : ℚ_[p]ˣ,
                ((PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x))⁻¹).val 0 0 =
                  (x⁻¹ : ℚ_[p]ˣ).val := fun x ↦ by
              have hmul : (PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x)) *
                  (PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x⁻¹)) = 1 :=
                Units.ext <| by
                  ext a b; fin_cases a; fin_cases b
                  simp [PaperLib.ZelevinskyLanglands.diagUnit_val]
              have heq : (PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x))⁻¹ =
                  PaperLib.ZelevinskyLanglands.diagUnit (fun _ : Fin 1 ↦ x⁻¹) :=
                inv_eq_of_mul_eq_one_right hmul
              rw [heq, PaperLib.ZelevinskyLanglands.diagUnit_val]; rfl
            simpa only [hinv] using Units.continuous_coe_inv⟩
      continuous_invFun := Units.continuous_iff.mpr
        ⟨(continuous_apply (0 : Fin 1)).comp
            ((continuous_apply (0 : Fin 1)).comp
              (Units.continuous_val (M := Matrix (Fin 1) (Fin 1) ℚ_[p]))),
         by
           have hinv : ∀ g : GL (Fin 1) ℚ_[p],
               ((Units.mk0 (g.val 0 0) (fun h0 ↦ by
                 have h1 := hmat_inv_mul g; rw [h0, zero_mul] at h1; exact zero_ne_one h1))⁻¹ :
                 ℚ_[p]ˣ).val = g.inv 0 0 := fun g ↦ by
             have h1 := hmat_inv_mul g
             have hne : g.val 0 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1
             exact (mul_left_cancel₀ hne (h1.trans (Units.mul_inv _).symm)).symm
           have hcont : Continuous (fun g : GL (Fin 1) ℚ_[p] ↦ g.inv 0 0) :=
             (continuous_apply (0 : Fin 1)).comp
               ((continuous_apply (0 : Fin 1)).comp
                 (Units.continuous_coe_inv (M := Matrix (Fin 1) (Fin 1) ℚ_[p])))
           exact hcont.congr fun g ↦ (hinv g).symm⟩ }
  let qmap : GL (Fin 1) ℚ_[p] →
      AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1) :=
    Quotient.mk (QuotientGroup.rightRel (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1))
  have hqmap_bij : Function.Bijective qmap := by
    refine ⟨fun g₁ g₂ h ↦ ?_, Quotient.exists_rep⟩
    have hrel : QuotientGroup.rightRel (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1) g₁ g₂ :=
      Quotient.exact h
    rw [QuotientGroup.rightRel_apply] at hrel
    have hmem : g₂ * g₁⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin 1) ℚ_[p] := by
      rwa [← CasselmanShalika.maxUnipotentSubgroup_eq_upperUnitriangularGroup]
    have hone : g₂ * g₁⁻¹ = 1 := Units.ext <| by
      ext i j; fin_cases i; fin_cases j
      exact TauCeti.UpperUnitriangularGroup.apply_diag ⟨g₂ * g₁⁻¹, hmem⟩ 0
    exact (mul_inv_eq_one.mp hone).symm
  let φ : ℚ_[p]ˣ →
      AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1) :=
    qmap ∘ toGL1
  have hφ_cont : Continuous φ := continuous_quot_mk.comp toGL1.continuous
  let μ : Measure (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1)) :=
    Measure.map φ (localMulHaar ℚ_[p])
  have hμ_open : ∀ K' : OpenSubgroup (GL (Fin 1) ℚ_[p]),
      IsCompact (K' : Set (GL (Fin 1) ℚ_[p])) →
      let S := qmap '' (K' : Set (GL (Fin 1) ℚ_[p]))
      MeasurableSet S ∧ 0 < μ S ∧ μ S < ⊤ := by
    intro K' hK'c
    let S := qmap '' (K' : Set (GL (Fin 1) ℚ_[p]))
    have hS_open : IsOpen S := by
      rw [isOpen_coinduced]
      change IsOpen (qmap ⁻¹' (qmap '' (K' : Set (GL (Fin 1) ℚ_[p]))))
      rw [Set.preimage_image_eq _ hqmap_bij.1]
      exact K'.isOpen
    have hS_meas : MeasurableSet S := hS_open.measurableSet
    have hpre : φ ⁻¹' S = toGL1 ⁻¹' (K' : Set (GL (Fin 1) ℚ_[p])) := by
      ext x; simp only [Set.mem_preimage, φ, Function.comp_apply, S]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rwa [← hqmap_bij.1 hxy], fun hx ↦ ⟨toGL1 x, hx, rfl⟩⟩
    have hU_open : IsOpen (φ ⁻¹' S) := by rw [hpre]; exact K'.isOpen.preimage toGL1.continuous
    have hU_comp : IsCompact (φ ⁻¹' S) := by
      rw [hpre]; exact toGL1.isClosedEmbedding.isCompact_preimage hK'c
    have hU_ne : (φ ⁻¹' S).Nonempty := ⟨1, by
      rw [hpre]; change toGL1 1 ∈ (K' : Set (GL (Fin 1) ℚ_[p]))
      have h1 : toGL1 1 = 1 := Units.ext <| by
        ext i j; fin_cases i; fin_cases j; simp [toGL1, PaperLib.ZelevinskyLanglands.diagUnit_val]
      rw [h1]; exact K'.one_mem⟩
    have hμS : μ S = localMulHaar ℚ_[p] (φ ⁻¹' S) :=
      Measure.map_apply hφ_cont.measurable hS_meas
    refine ⟨hS_meas, ?_, ?_⟩
    · rw [hμS]; exact hU_open.measure_pos (localMulHaar ℚ_[p]) hU_ne
    · rw [hμS]; exact hU_comp.measure_lt_top
  have hW₂_L : ∀ (u : AutomorphicForm.maxUnipotentSubgroup ℚ_[p] 1) (_ : GL (Fin 1) ℚ_[p]),
      (1 : ℂ) = (PaperLib.ZelevinskyLanglands.genericUnipotentChar ℚ_[p] 1 ψ u)⁻¹ * 1 := by
    intro u _
    have hsd : AutomorphicForm.superdiagSum u.1.val = 0 := by
      rw [AutomorphicForm.superdiagSum_def]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    rw [PaperLib.ZelevinskyLanglands.genericUnipotentChar_apply, hsd, AddChar.map_zero_eq_one,
      inv_one, mul_one]
  have hW₂_R : ∃ K : OpenSubgroup (GL (Fin 1) ℚ_[p]), IsCompact (K : Set (GL (Fin 1) ℚ_[p])) ∧
      ∀ k ∈ K, ∀ _ : GL (Fin 1) ℚ_[p], (1 : ℂ) = 1 :=
    ⟨⟨PaperLib.ZelevinskyLanglands.glIntCompactSubgroup ℚ_[p] 1,
      PaperLib.ZelevinskyLanglands.isOpen_glIntCompactSubgroup ℚ_[p] 1⟩,
      PaperLib.ZelevinskyLanglands.isCompact_glIntCompactSubgroup ℚ_[p] 1, fun _ _ _ ↦ rfl⟩
  obtain ⟨K₂, _, W₁, hK₂c, hK₂, _, _, hW₁_sm, hW₁_supp, hInt⟩ :=
    exists_kirillovTestWhittaker_jpssUnequalRankIntegral_eq_one (n := 2) (by omega) hψ
      (W₂ := fun _ ↦ 1) hW₂_L hW₂_R one_ne_zero μ hμ_open
  exact ⟨ψ, μ, K₂, W₁, hψ, hμ_open, hK₂c, hK₂, hW₁_sm, hW₁_supp, hInt⟩

/-- Zero-hypothesis specialization of both `jpss_complete_witness_padic` and
`jpss_kirillov_witness_padic` to $\mathbb{Q}_2$. -/
theorem jpss_complete_witness_padic_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
    have : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
    let _ : MeasurableSpace (AutomorphicForm.RightCosetQuotient
      (AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 1)) :=
      borel (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 1))
    (∀ s : ℂ, localLFactor (Nat.card 𝓀[ℚ_[2]] : ℝ) (steinbergGL2FractionalIdeal ℚ_[2]) s =
      (1 - (2 : ℂ) ^ (-s))⁻¹ * (1 - (2 : ℂ) ^ (-(s + 1)))⁻¹) ∧
    (∃ (ψ : AddChar ℚ_[2] ℂ) (μ : Measure (AutomorphicForm.RightCosetQuotient
        (AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 1)))
      (K₂ : OpenSubgroup (GL (Fin 2) ℚ_[2])) (W₁ : GL (Fin 2) ℚ_[2] → ℂ),
      ZelevinskyLanglands.IsSmoothUnitaryChar ψ ∧
      (∀ K' : OpenSubgroup (GL (Fin 1) ℚ_[2]),
        IsCompact (K' : Set (GL (Fin 1) ℚ_[2])) →
        let S := Quotient.mk (QuotientGroup.rightRel
          (AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 1)) '' (K' : Set (GL (Fin 1) ℚ_[2]))
        MeasurableSet S ∧ 0 < μ S ∧ μ S < ⊤) ∧
      IsCompact (K₂ : Set (GL (Fin 2) ℚ_[2])) ∧
      IsSmoothWhittaker ℚ_[2] 2 ψ W₁ ∧
      (∀ g : GL (Fin 2) ℚ_[2], W₁ g ≠ 0 →
        ∃ (u : AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 2) (k : K₂),
          g = (u : GL (Fin 2) ℚ_[2]) * k.1) ∧
      ∀ s : ℂ, jpssUnequalRankIntegral ℚ_[2] (by omega : 1 < 2) μ W₁ (fun _ ↦ 1) s = 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ
  have : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
  let _ : MeasurableSpace (AutomorphicForm.RightCosetQuotient
    (AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 1)) :=
    borel (AutomorphicForm.RightCosetQuotient (AutomorphicForm.maxUnipotentSubgroup ℚ_[2] 1))
  obtain ⟨ψ, μ, K₂, W₁, hψ, hμ, hK₂c, _, hW₁_sm, hW₁_supp, hInt⟩ := jpss_kirillov_witness_padic 2
  exact ⟨(jpss_complete_witness_padic 2).2.2.2.2.2.2.2.1,
    ⟨ψ, μ, K₂, W₁, hψ, hμ, hK₂c, hW₁_sm, hW₁_supp, hInt⟩⟩

end PadicWitnesses

end PaperLib.LocalRankinSelberg
