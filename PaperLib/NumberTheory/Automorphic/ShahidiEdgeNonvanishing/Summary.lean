module

public import PaperLib.NumberTheory.Automorphic.GindikinKarpelevichProduct.Summary
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.BruhatConstantTerm
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.CasselmanShalikaLocal
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.ClassicalEdgeExamples
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.ConstantTermUnitarity
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.FourierWhittakerPoles
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.MaximalParabolicAdjoint
public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.UnramifiedAddChar

@[expose] public section

/-!
# Langlands–Shahidi Constant Terms, Whittaker Poles, and $\mathrm{Re}(s) = 1$ Non-Vanishing

This module synthesizes the Langlands–Shahidi edge non-vanishing theory from
Gindikin–Karpelevich
intertwining product (`AutomorphicForm.GindikinKarpelevich`) through the seven local, constant-term,
and analytic sub-pillars of Shahidi's edge non-vanishing theorem (Langlands 1971, 1976,
Casselman & Shalika 1980, Shahidi 1981):

1. **Maximal Parabolic Adjoint Root Decompositions (`AdjointRoots`)**: height-graded adjoint actions
   $r_1, \dots, r_m$ on $\hat{\mathfrak{n}}_P$ factoring unramified Gindikin–Karpelevich products as
   $\prod_{j = 1}^m L(j s, \pi, r_j) / L(1 + j s, \pi, r_j)$ across $\mathrm{GL}_{n_1 + n_2}$,
   $B_n$, $C_n$, and $G_2$.
2. **Unramified Characters & Casselman–Shalika Whittaker Formula (`CasselmanShalika`)**: local
   conductor-$0$ additive characters (`padicTateAddChar`) and unramified Whittaker integral
   evaluation $\prod_{j = 1}^m L(1 + j s, \pi_v, r_j)^{-1}$ versus ramified conductor-$1$ vanishing.
3. **Bruhat Unfolding, Constant-Term Unitarity, & Imaginary-Axis Holomorphy (`ConstantTerm`)**:
   cuspidal Fubini annihilation of intermediate Bruhat cells, self-associate two-term reduction
   $f_s + M(w_0, s) f_s$, Maass–Selberg norm bounds, and pole-freeness
   $\mathrm{ord}_{i t}(M_{w_0}) \ge 0$ of every `IsMeromorphicUnitaryFamily` across
   $\mathrm{Re}(s) = 0$.
4. **Big-Cell Test Sections & Fourier–Whittaker Pole-Zero Identity (`WhittakerPoles`)**: compactly
   supported archimedean and nonarchimedean big-cell sections with $W_v(s) \equiv 1$ and the exact
   order balance $\mathrm{ord}_{i t}(E_\psi) + \sum_{j = 1}^m \mathrm{ord}_{i t}(L^S(1 + j s, r_j))
   = 0$.
5. **Classical Edge Realizations (`EdgeExamples`)**: analytic continuation of
   $\Lambda(s) / \Lambda(s + 1)$, congruence scattering matrices, isobaric
   $\mathrm{GL}_{n_1} \times \mathrm{GL}_{n_2}$ Rankin–Selberg $L$-functions, and two-step
   $\mathrm{Sp}_4$ Siegel parabolic denominators.

## Main Synthesized Results

* `padicSphericalWhittakerIntegral` and `padicRankOneIntertwining_eq_whittaker_ratio`: genuine
  $p$-adic Casselman–Shalika Whittaker Bochner integral against `padicTateAddChar` and the exact
  ratio identity expressing `GindikinKarpelevich.padicRankOneIntertwining p s` as
  $W_p^\circ(s) / W_p^\circ(s - 1)$ for $\mathrm{Re}(s) > 1$.
* `shahidi_unitary_edge_nonvanishing` and `shahidi_unitary_inductive_edge_nonvanishing`: unified
  operator-to-$L$-function theorems deducing $L^S(1 + j i t, \pi, r_j) \neq 0$ and
  $E_\psi(i t) \neq 0$ directly from `ConstantTerm.IsMeromorphicUnitaryFamily` on a Hilbert space
  together with compactly supported big-cell Whittaker non-vanishing.
* `adelicSL2_intertwining_and_edge_synthesis`: end-to-end global bridge uniting
  `GindikinKarpelevich.adelicSL2IntertwiningScalar` on $\mathrm{Re}(s) > 1$ with
  `EdgeExamples.sl2CompletedScattering` on $\mathrm{Re}(s) = 0$ ($t \neq 0$), establishing
  unitarity, $\zeta(1 + i t) \neq 0$, congruence pole-freeness, and $t = 0$ limit sharpness.
* `classical_parabolic_adjoint_and_edge_synthesis`: unified local-to-global theorem for maximal
  block $\mathrm{GL}_{n_1 + n_2}$ and Siegel $\mathrm{Sp}_4$ / $\mathrm{SO}_5$ parabolics.
* `langlandsShahidi_edge_sharpness_suite` and `langlandsShahidi_intertwining_edge_examples`:
  four-way obstruction sharpness suite and concrete unconditional edge non-vanishing examples.
-/

open MeasureTheory Complex Filter NumberField ValuativeRel
open scoped Topology InnerProductSpace

namespace AutomorphicForm.LanglandsShahidi

/-! ### Section 1: Unramified $p$-Adic Whittaker Integrals vs. Intertwining Ratios -/

/-- The unramified $p$-adic spherical Whittaker Bochner integral on $\mathrm{SL}_2(\mathbb{Q}_p)$
against Tate's conductor-$0$ additive character `CasselmanShalika.padicTateAddChar p`, integrated
with respect to the normalized self-dual additive Haar measure $\mu_p(\mathbb{Z}_p) = 1$. -/
noncomputable def padicSphericalWhittakerIntegral (p : Nat.Primes) (s : ℂ) : ℂ :=
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  ∫ x : ℚ_[p.1],
    CasselmanShalika.sphericalWhittakerKernel ℚ_[p.1] 1 s x *
      star (CasselmanShalika.padicTateAddChar p.1 x)
    ∂(TauCeti.localAddHaar ℚ_[p.1])

/-- Global bad-place Whittaker test factor over a finite set $S$ of ramified primes together with
the real archimedean place $\infty$ at frequency $\xi \in \mathbb{R}$, built from the compactly
supported big-cell Bruhat and wave-packet sections. -/
noncomputable def badPlaceGlobalWhittakerTest (ξ : ℝ) (S : Finset Nat.Primes) (s : ℂ) : ℂ :=
  WhittakerPoles.archimedeanBigCellWhittaker ξ s *
    WhittakerPoles.finitePlaceWhittakerProduct S
      (fun p : Nat.Primes ↦
        let _ : Fact p.1.Prime := ⟨p.2⟩
        let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
        have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
        WhittakerPoles.nonarchimedeanBigCellWhittaker ℚ_[p.1]
          (CasselmanShalika.padicTateAddChar p.1))
      s

/-- Every bad-place global big-cell Whittaker test factor evaluates identically to $1$ across all
$s \in \mathbb{C}$. -/
@[simp]
theorem badPlaceGlobalWhittakerTest_eq_one (ξ : ℝ) (S : Finset Nat.Primes) (s : ℂ) :
    badPlaceGlobalWhittakerTest ξ S s = 1 := by
  unfold badPlaceGlobalWhittakerTest
  rw [WhittakerPoles.archimedeanBigCellWhittaker_eq_one, one_mul]
  refine WhittakerPoles.finitePlaceWhittakerProduct_eq_one S (fun p _ z ↦ ?_) s
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  have hψ := CasselmanShalika.isConductorZeroAddChar_padicTateAddChar p.1
  exact WhittakerPoles.nonarchimedeanBigCellWhittaker_eq_one ℚ_[p.1] hψ.norm_apply z

/-- Zero meromorphic order of `badPlaceGlobalWhittakerTest ξ S` at every spectral point $s_0$. -/
@[simp]
theorem meromorphicOrderAt_badPlaceGlobalWhittakerTest (ξ : ℝ) (S : Finset Nat.Primes) (s₀ : ℂ) :
    meromorphicOrderAt (badPlaceGlobalWhittakerTest ξ S) s₀ = 0 := by
  have han : AnalyticAt ℂ (badPlaceGlobalWhittakerTest ξ S) s₀ := by
    have hcongr : badPlaceGlobalWhittakerTest ξ S = fun _ : ℂ ↦ (1 : ℂ) := by
      ext s
      exact badPlaceGlobalWhittakerTest_eq_one ξ S s
    rw [hcongr]
    exact analyticAt_const
  have hord : analyticOrderAt (badPlaceGlobalWhittakerTest ξ S) s₀ = 0 := by
    rw [han.analyticOrderAt_eq_zero, badPlaceGlobalWhittakerTest_eq_one]
    exact one_ne_zero
  rw [han.meromorphicOrderAt_eq, hord]
  rfl

/-- Analyticity and non-vanishing of `badPlaceGlobalWhittakerTest ξ S` at every
$s_0 \in \mathbb{C}$. -/
theorem analyticAt_and_ne_zero_badPlaceGlobalWhittakerTest (ξ : ℝ) (S : Finset Nat.Primes)
    (s₀ : ℂ) :
    AnalyticAt ℂ (badPlaceGlobalWhittakerTest ξ S) s₀ ∧
      badPlaceGlobalWhittakerTest ξ S s₀ ≠ 0 := by
  have hcongr : badPlaceGlobalWhittakerTest ξ S = fun _ : ℂ ↦ (1 : ℂ) := by
    ext s
    exact badPlaceGlobalWhittakerTest_eq_one ξ S s
  refine ⟨?_, ?_⟩
  · rw [hcongr]
    exact analyticAt_const
  · rw [badPlaceGlobalWhittakerTest_eq_one]
    exact one_ne_zero

/-- Casselman–Shalika evaluation of `padicSphericalWhittakerIntegral p s` for $\mathrm{Re}(s) > 0$:
the unramified $p$-adic Whittaker integral equals $1 - p^{-(s + 1)}$. -/
theorem padicSphericalWhittakerIntegral_eq (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    padicSphericalWhittakerIntegral p s = 1 - (p : ℂ) ^ (-(s + 1)) := by
  unfold padicSphericalWhittakerIntegral
  let _ : Fact p.1.Prime := ⟨p.2⟩
  let _ : MeasurableSpace ℚ_[p.1] := borel ℚ_[p.1]
  have _ : BorelSpace ℚ_[p.1] := ⟨rfl⟩
  have hψ := CasselmanShalika.isConductorZeroAddChar_padicTateAddChar p.1
  have hcard : Nat.card 𝓀[ℚ_[p.1]] = p.1 := _root_.Padic.natCard_residueField p.1
  have hp1 : (1 : ℝ) < p.1 := by exact_mod_cast p.2.one_lt
  have hconv : ‖(1 : ℂ)‖ * (Nat.card 𝓀[ℚ_[p.1]] : ℝ) ^ (-s.re) < 1 := by
    rw [norm_one, one_mul, hcard]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)
  have hint := CasselmanShalika.integral_sphericalWhittakerKernel_mul_star hψ hconv
  rw [one_mul, hcard] at hint
  exact hint

/-- Explicit evaluation of the $2$-adic spherical Whittaker integral at $s = 1$:
$1 - 2^{-2} = 3 / 4$. -/
@[simp]
theorem padicSphericalWhittakerIntegral_two_one :
    padicSphericalWhittakerIntegral ⟨2, Nat.prime_two⟩ 1 = (3 : ℂ) / 4 := by
  rw [padicSphericalWhittakerIntegral_eq ⟨2, Nat.prime_two⟩ (by norm_num)]
  push_cast
  rw [show -((1 : ℂ) + 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast]
  norm_num

/-- **Local Gindikin–Karpelevich / Casselman–Shalika Ratio Synthesis**: for every prime $p$ and
$\mathrm{Re}(s) > 1$, both `padicSphericalWhittakerIntegral p s` and
`padicSphericalWhittakerIntegral p (s - 1)` converge, and their ratio equals the $p$-adic
Gindikin–Karpelevich intertwining integral `GindikinKarpelevich.padicRankOneIntertwining p s`. -/
theorem padicRankOneIntertwining_eq_whittaker_ratio (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    GindikinKarpelevich.padicRankOneIntertwining p s =
      padicSphericalWhittakerIntegral p s / padicSphericalWhittakerIntegral p (s - 1) := by
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  have hs1 : 0 < (s - 1).re := by
    simp only [sub_re, one_re]
    linarith
  rw [GindikinKarpelevich.padicRankOneIntertwining_eq_eulerQuotient p hs0,
    padicSphericalWhittakerIntegral_eq p hs0,
    padicSphericalWhittakerIntegral_eq p hs1]
  have hshift : -((s - 1) + 1) = -s := by ring
  rw [hshift]

/-! ### Section 2: Unitary Operator-to-$L$-Function Edge Non-Vanishing Theorems -/

/-- **Unitary Matrix-Coefficient Pole-Freeness on $\mathrm{Re}(s) = 0$**: for any meromorphic
unitary intertwining operator family `M` on a complete inner-product space $H$ outside a discrete
exceptional set $S \subset \mathbb{C}$, every matrix coefficient
$s \mapsto \langle u, M(s) v \rangle$
is meromorphic and pole-free ($\mathrm{ord}_{i t} \ge 0$) across the entire imaginary axis. -/
theorem meromorphicAt_and_order_nonneg_unitary_matrixCoeff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Set ℂ} {M : ℂ → (H →L[ℂ] H)}
    (hM : ConstantTerm.IsMeromorphicUnitaryFamily S M) (u v : H) (t : ℝ) :
    MeromorphicAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t : ℂ)) ∧
      0 ≤ meromorphicOrderAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t : ℂ)) := by
  have hmero : MeromorphicAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t : ℂ)) :=
    ConstantTerm.meromorphicAt_inner_matrixCoeff (hM.1 (Complex.I * (t : ℂ))) u v
  obtain ⟨G, hG_an, hMG⟩ := hM.exists_analyticAt_imagAxis t
  have hcont : ContinuousAt G (Complex.I * (t : ℂ)) := hG_an.continuousAt
  have hG_bdd : ∀ᶠ s in 𝓝 (Complex.I * (t : ℂ)), ‖G s‖ ≤ ‖G (Complex.I * (t : ℂ))‖ + 1 := by
    have hlt : ‖G (Complex.I * (t : ℂ))‖ < ‖G (Complex.I * (t : ℂ))‖ + 1 :=
      lt_add_one ‖G (Complex.I * (t : ℂ))‖
    exact (hcont.norm.eventually (gt_mem_nhds hlt)).mono fun _ hs ↦ le_of_lt hs
  have hM_bdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] (Complex.I * (t : ℂ)), ‖M s v‖ ≤ C := by
    refine ⟨(‖G (Complex.I * (t : ℂ))‖ + 1) * ‖v‖, ?_⟩
    filter_upwards [hMG, nhdsWithin_le_nhds hG_bdd] with s hMs hGs
    rw [hMs]
    exact le_trans (ContinuousLinearMap.le_opNorm (G s) v)
      (mul_le_mul_of_nonneg_right hGs (norm_nonneg v))
  exact ⟨hmero,
    (ConstantTerm.matrixCoeff_meromorphicOrderAt_nonneg_and_analytic_imagAxis hmero hM_bdd).1⟩

/-- **Langlands–Shahidi Unitary Edge Non-Vanishing Theorem**: let `M` be a meromorphic
unitary intertwining operator family on a Hilbert space $H$, let $u, v \in H$ define the scalar
intertwining matrix coefficient $m_{u,v}(s) = \langle u, M(s) v \rangle$, let $\xi \in \mathbb{R}$
and $S$ be the finite set of ramified primes with compactly supported big-cell Whittaker product
`badPlaceGlobalWhittakerTest ξ S`, and suppose the Eisenstein Fourier–Whittaker coefficient $E_\psi$
satisfies:
1. $E_\psi(s) \prod_{j=1}^m L^S(1 + j s, \pi, r_j) = \mathcal{W}_S(s)$ on a punctured neighborhood
   of $i t$, where each $L^S(w, \pi, r_j)$ is analytic at $1 + j i t$, and
2. any pole of $E_\psi$ at $i t$ forces a pole of $m_{u,v}$ at $i t$ (via $E_\psi = A \cdot m_{u,v}$
   with $A$ analytic at $i t$).

Then every partial Langlands–Shahidi $L$-function $L^S(1 + j i t, \pi, r_j)$ ($1 \le j \le m$) is
non-zero, $\mathrm{ord}_{i t}(E_\psi) = 0$, and $E_\psi(i t) \neq 0$ whenever $E_\psi$ is analytic
at $i t$. -/
theorem shahidi_unitary_edge_nonvanishing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S_exc : Set ℂ} {M : ℂ → (H →L[ℂ] H)}
    (hM : ConstantTerm.IsMeromorphicUnitaryFamily S_exc M) (u v : H)
    (ξ : ℝ) (S_bad : Finset Nat.Primes)
    {m : ℕ} {L : Fin m → ℂ → ℂ} {E_ψ A : ℂ → ℂ} {t : ℝ}
    (hA_an : AnalyticAt ℂ A (Complex.I * (t : ℂ)))
    (hfac : E_ψ =ᶠ[𝓝[≠] (Complex.I * (t : ℂ))] fun s ↦ A s * ⟪u, M s v⟫_ℂ)
    (hL_an : ∀ j : Fin m, AnalyticAt ℂ (L j) (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * (t : ℂ))))
    (hE : MeromorphicAt E_ψ (Complex.I * (t : ℂ)))
    (hrel : E_ψ * WhittakerPoles.shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * (t : ℂ))]
      badPlaceGlobalWhittakerTest ξ S_bad) :
    (∀ j : Fin m, L j (1 + ((j.1 + 1 : ℕ) : ℂ) * (Complex.I * (t : ℂ))) ≠ 0) ∧
      meromorphicOrderAt E_ψ (Complex.I * (t : ℂ)) = 0 ∧
      (AnalyticAt ℂ E_ψ (Complex.I * (t : ℂ)) → E_ψ (Complex.I * (t : ℂ)) ≠ 0) := by
  have hmat := meromorphicAt_and_order_nonneg_unitary_matrixCoeff hM u v t
  have hpole :
      meromorphicOrderAt E_ψ (Complex.I * (t : ℂ)) < 0 →
        meromorphicOrderAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t : ℂ)) < 0 :=
    WhittakerPoles.meromorphicOrderAt_neg_imp_intertwining_neg_of_analytic_mul hA_an hmat.1 hfac
  have hW := analyticAt_and_ne_zero_badPlaceGlobalWhittakerTest ξ S_bad (Complex.I * (t : ℂ))
  have hmain := WhittakerPoles.shahidi_edge_nonvanishing_of_holomorphic
    hpole hmat.2 hL_an hW.1 hW.2 hE hrel
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

/-- **Multi-Step Inductive Unitary Edge Non-Vanishing Theorem ($m \ge 2$)**: when higher adjoint
factors $L^S(1 + j s, \pi, r_j)$ ($j \ge 2$) are merely meromorphic and pole-free at $s = i t$ while
the height-$1$ factor $L^S(w, \pi, r_1)$ is analytic at $1 + i t$, unitarity of `M` still forces
$L^S(1 + i t, \pi, r_1) \neq 0$. -/
theorem shahidi_unitary_inductive_edge_nonvanishing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S_exc : Set ℂ} {M : ℂ → (H →L[ℂ] H)}
    (hM : ConstantTerm.IsMeromorphicUnitaryFamily S_exc M) (u v : H)
    (ξ : ℝ) (S_bad : Finset Nat.Primes)
    {m : ℕ} (hm2 : 2 ≤ m) {L : Fin m → ℂ → ℂ} {E_ψ A : ℂ → ℂ} {t : ℝ}
    (hA_an : AnalyticAt ℂ A (Complex.I * (t : ℂ)))
    (hfac : E_ψ =ᶠ[𝓝[≠] (Complex.I * (t : ℂ))] fun s ↦ A s * ⟪u, M s v⟫_ℂ)
    (hL0_an : AnalyticAt ℂ (L ⟨0, Nat.zero_lt_of_lt hm2⟩) (1 + Complex.I * (t : ℂ)))
    (hL_mer : ∀ j : Fin m, j ≠ ⟨0, Nat.zero_lt_of_lt hm2⟩ →
      MeromorphicAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * (t : ℂ)))
    (hL_nonneg : ∀ j : Fin m, j ≠ ⟨0, Nat.zero_lt_of_lt hm2⟩ →
      0 ≤ meromorphicOrderAt (fun s ↦ L j (1 + ((j.1 + 1 : ℕ) : ℂ) * s)) (Complex.I * (t : ℂ)))
    (hE : MeromorphicAt E_ψ (Complex.I * (t : ℂ)))
    (hrel : E_ψ * WhittakerPoles.shahidiDenominator m L =ᶠ[𝓝[≠] (Complex.I * (t : ℂ))]
      badPlaceGlobalWhittakerTest ξ S_bad) :
    L ⟨0, Nat.zero_lt_of_lt hm2⟩ (1 + Complex.I * (t : ℂ)) ≠ 0 := by
  have hmat := meromorphicAt_and_order_nonneg_unitary_matrixCoeff hM u v t
  have hpole :
      meromorphicOrderAt E_ψ (Complex.I * (t : ℂ)) < 0 →
        meromorphicOrderAt (fun s : ℂ ↦ ⟪u, M s v⟫_ℂ) (Complex.I * (t : ℂ)) < 0 :=
    WhittakerPoles.meromorphicOrderAt_neg_imp_intertwining_neg_of_analytic_mul hA_an hmat.1 hfac
  have hW := analyticAt_and_ne_zero_badPlaceGlobalWhittakerTest ξ S_bad (Complex.I * (t : ℂ))
  exact WhittakerPoles.shahidi_inductive_edge_nonvanishing_of_intertwining
    hm2 hpole hmat.2 hL0_an hL_mer hL_nonneg hW.1 hW.2 hE hrel

/-! ### Section 3: Global SL(2), Rankin–Selberg, and Siegel Edge Synthesis -/

/-- **End-to-End Global $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ Intertwining-to-Edge Theorem**:
bridges the convergent adelic integral-Euler-product
`GindikinKarpelevich.adelicSL2IntertwiningScalar`
on $\mathrm{Re}(s) > 1$ directly to the meromorphically continued scattering ratio
`EdgeExamples.sl2CompletedScattering` on $\mathrm{Re}(s) = 0$:
1. on $\mathrm{Re}(s) > 1$, the adelic integral-Euler-product coincides identically with
   `EdgeExamples.sl2CompletedScattering s`,
2. for every $t \in \mathbb{R}$ with $t \neq 0$, `sl2CompletedScattering (I * t)` is differentiable
   and unitary ($\|c(i t)\| = 1$), `invCompletedZetaShift (I * t) ≠ 0`, and $\zeta(1 + i t) \neq 0$,
3. for every congruence level $Q$ and $h > 0$, `congruenceShahidiScattering h Q` is pole-free across
   all of $\mathrm{Re}(s) = 0$,
4. at the symmetry point $s = 0$, `sl2CompletedScattering` tends to $-1$ while
   `invCompletedZetaShift` tends to $0$. -/
theorem adelicSL2_intertwining_and_edge_synthesis :
    (∀ s : ℂ, 1 < s.re →
      GindikinKarpelevich.adelicSL2IntertwiningScalar s =
        EdgeExamples.sl2CompletedScattering s) ∧
      (∀ t : ℝ, t ≠ 0 →
        DifferentiableAt ℂ EdgeExamples.sl2CompletedScattering (Complex.I * (t : ℂ)) ∧
          ‖EdgeExamples.sl2CompletedScattering (Complex.I * (t : ℂ))‖ = 1 ∧
          EdgeExamples.invCompletedZetaShift (Complex.I * (t : ℂ)) ≠ 0 ∧
          riemannZeta (1 + Complex.I * (t : ℂ)) ≠ 0) ∧
      (∀ (h Q : ℕ) (t : ℝ), 0 < h →
        0 ≤ meromorphicOrderAt (EdgeExamples.congruenceShahidiScattering h Q)
          (Complex.I * (t : ℂ))) ∧
      Tendsto EdgeExamples.sl2CompletedScattering (𝓝[≠] 0) (𝓝 (-1)) ∧
      Tendsto EdgeExamples.invCompletedZetaShift (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨?_, ?_, ?_,
    EdgeExamples.tendsto_sl2CompletedScattering_zero,
    EdgeExamples.tendsto_invCompletedZetaShift_zero⟩
  · intro s hs
    rw [GindikinKarpelevich.adelicSL2IntertwiningScalar_eq_completedZeta_div hs,
      EdgeExamples.sl2CompletedScattering_def]
  · intro t ht
    exact ⟨EdgeExamples.differentiableAt_sl2CompletedScattering_imagAxis ht,
      EdgeExamples.norm_sl2CompletedScattering_imagAxis ht,
      EdgeExamples.invCompletedZetaShift_imagAxis_ne_zero ht,
      EdgeExamples.riemannZeta_one_add_imagAxis_ne_zero t⟩
  · intro h Q t hh
    exact EdgeExamples.meromorphicOrderAt_congruenceShahidiScattering_imagAxis_nonneg hh t

/-- **Classical Maximal Parabolic Adjoint & Edge Synthesis ($\mathrm{GL}_{n_1 + n_2}$ and Siegel
$\mathrm{Sp}_4 / \mathrm{SO}_5$)**: unites the local root-theoretic Gindikin–Karpelevich adjoint
decompositions (`AdjointRoots`) with global edge non-vanishing (`EdgeExamples`):
1. for maximal block parabolics of $\mathrm{GL}_{n_1 + n_2}$ ($m = 1$), the unramified
   Gindikin–Karpelevich ratio equals the Rankin–Selberg Euler ratio, and globally every isobaric
   Rankin–Selberg $L$-function $L(1 + i t, \chi \times \psi)$ is non-zero for $t \neq 0$,
2. for the Siegel parabolic of type $B_n$ / $\hat{\mathfrak{g}} = \mathfrak{sp}_{2n}(\mathbb{C})$
   ($m = 2$), the unramified Gindikin–Karpelevich ratio factors into standard ($j = 1$) times
   exterior-square ($j = 2$) Euler ratios, strictly distinct from the $j = 1$ truncation on
   $\mathrm{Sp}_4$, while globally `siegelTwoStepDenominator χ₁ χ₂ (I * t) ≠ 0` for all $t \neq 0$
   (and for all $t \in \mathbb{R}$ including $t = 0$ on the distinct pair
   `chi8Complex`, `chi8PrimeComplex`). -/
theorem classical_parabolic_adjoint_and_edge_synthesis :
    (∀ {n₁ n₂ : ℕ} (q : ℂ) (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ) (s : ℂ),
      AdjointRoots.gindikinKarpelevichRatio (AdjointRoots.glBlockHeight n₁ n₂) q
          (AdjointRoots.glBlockRootChar α β) s =
        AdjointRoots.rankinSelbergLFactor q α β s /
          AdjointRoots.rankinSelbergLFactor q α β (1 + s)) ∧
      (∀ {N n₁ n₂ : ℕ} [NeZero N] (χ : Fin n₁ → DirichletCharacter ℂ N)
          (ψ : Fin n₂ → DirichletCharacter ℂ N) {t : ℝ}, t ≠ 0 →
        EdgeExamples.isobaricRankinSelbergL χ ψ (1 + Complex.I * (t : ℂ)) ≠ 0) ∧
      (∀ {n : ℕ} (q : ℂ) (α : Fin n → ℂ) (s : ℂ),
        AdjointRoots.gindikinKarpelevichRatio (@AdjointRoots.bnSiegelHeight n) q
            (AdjointRoots.bnRootChar α) s =
          (AdjointRoots.standardLFactor q α s / AdjointRoots.standardLFactor q α (s + 1)) *
            (AdjointRoots.exteriorSquareLFactor q α (2 * s) /
              AdjointRoots.exteriorSquareLFactor q α (2 * s + 1))) ∧
      (∀ {N : ℕ} [NeZero N] (χ₁ χ₂ : DirichletCharacter ℂ N) {t : ℝ}, t ≠ 0 →
        EdgeExamples.siegelTwoStepDenominator χ₁ χ₂ (Complex.I * (t : ℂ)) ≠ 0) ∧
      (∀ t : ℝ,
        EdgeExamples.siegelTwoStepDenominator EdgeExamples.chi8Complex
          EdgeExamples.chi8PrimeComplex (Complex.I * (t : ℂ)) ≠ 0) := by
  refine ⟨fun q α β s ↦ AdjointRoots.glBlock_gindikinKarpelevichRatio_eq q α β s,
    fun {N n₁ n₂} [NeZero N] χ ψ {t} ht ↦
      EdgeExamples.isobaricRankinSelbergL_edge_ne_zero_of_ne_zero χ ψ ht,
    fun q α s ↦ AdjointRoots.bn_siegel_gindikinKarpelevichRatio_eq q α s,
    fun {N} [NeZero N] χ₁ χ₂ {t} ht ↦
      EdgeExamples.siegelTwoStepDenominator_apply_imagAxis_ne_zero χ₁ χ₂ ht,
    EdgeExamples.chi8_siegel_regular_nonvanishing_witness.2.2⟩

/-! ### Section 4: Four-Way Obstruction Sharpness Suite and Concrete Edge Examples -/

/-- **Compiled Four-Way Obstruction Sharpness Suite for Langlands–Shahidi Non-Vanishing**:
1. (*Self-dual $t = 0$ constant-term cancellation*): at $t = 0$, $M(0) = -\mathrm{id}$ annihilates
   `ConstantTerm.constantTermWave` identically across all $a > 0$,
2. (*Non-unitary operator dilation failure*): $s \mapsto 2\,\mathrm{id}_{\mathbb{C}}$ fails
   `ConstantTerm.IsMeromorphicUnitaryFamily` for every discrete $S \subset \mathbb{C}$,
3. (*Two-step $j = 2$ pole obstruction at $s = 0$*): without pole-freeness of the second adjoint
   factor $L(1 + 2s, \pi, r_2)$, $L(1 + s, \pi, r_1)$ can vanish at $s = 0$, and for the quadratic
   character `chi4Complex` the Siegel two-step denominator blows up at $s = 0$,
4. (*Missing $j = 2$ root-space truncation failure*): omitting the height-$2$ exterior-square factor
   on $\mathrm{Sp}_4$ breaks the Gindikin–Karpelevich ratio identity (`21 / 8 ≠ 9 / 4`). -/
theorem langlandsShahidi_edge_sharpness_suite :
    (¬ ∀ (t : ℝ) (f : ℂ), f ≠ 0 →
      ∃ a : ℝ, 0 < a ∧
        ConstantTerm.constantTermWave t f
          (ConstantTerm.cayleyUnitaryOp 1 (Complex.I * (t : ℂ)) f) a ≠ 0) ∧
      (∀ S : Set ℂ,
        ¬ ConstantTerm.IsMeromorphicUnitaryFamily S
          (fun _ : ℂ ↦ (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)) ∧
      (¬ AnalyticAt ℂ
        (EdgeExamples.siegelTwoStepDenominator EdgeExamples.chi4Complex EdgeExamples.chi4Complex)
        0) ∧
      (¬ ∀ (q : ℝ) (α : Fin 2 → ℂ) (s : ℂ),
        1 < q → α 0 * α 1 ≠ 0 →
        AdjointRoots.gindikinKarpelevichRatio (@AdjointRoots.bnSiegelHeight 2) (q : ℂ)
            (AdjointRoots.bnRootChar α) s =
          AdjointRoots.unramifiedAdjointLFactor (@AdjointRoots.bnSiegelHeight 2) 1 (q : ℂ)
              (AdjointRoots.bnRootChar α) s /
            AdjointRoots.unramifiedAdjointLFactor (@AdjointRoots.bnSiegelHeight 2) 1 (q : ℂ)
              (AdjointRoots.bnRootChar α) (1 + s)) := by
  refine ⟨?_,
    ConstantTerm.not_isMeromorphicUnitaryFamily_const_two,
    EdgeExamples.chi4Complex_siegel_pole_sharpness.2.2.2.2.1,
    AdjointRoots.not_forall_spFour_siegelRatio_eq_heightOne⟩
  refine ConstantTerm.not_forall_freq_exists_pos_constantTermWave_ne_zero
    (M := fun z x ↦ ConstantTerm.cayleyUnitaryOp 1 z x) fun v : ℂ ↦ ?_
  rw [ConstantTerm.cayleyUnitaryOp_def, ConstantTerm.cayleyUnitaryScalar_zero zero_lt_one]
  simp

/-- **Unconditional Langlands–Shahidi Intertwining and Edge Non-Vanishing Examples**:
simultaneously verifies:
1. the convergent global $\mathrm{SL}_2(\mathbb{A}_{\mathbb{Q}})$ Gindikin–Karpelevich product at
   $s = 2$ and its exact local $2$-adic Whittaker ratio $(3/4)$ at $s = 1$,
2. a concrete non-zero parabolically cuspidal function on $\mathrm{GL}_2(\mathbb{A}_{\mathbb{Q}})$,
3. rank-two Weyl-swap Cayley `IsMeromorphicUnitaryFamily` pole-freeness across $\mathrm{Re}(s) = 0$,
4. global $\mathrm{Re}(s) = 1$ non-vanishing $\zeta(1 + i) \neq 0$, unitarity
   $\|\Lambda(i)/\Lambda(1 + i)\| = 1$, and Siegel two-step non-vanishing on `chi8Complex` $\times$
   `chi8PrimeComplex` at $t = 1$ and $t = 0$. -/
theorem langlandsShahidi_intertwining_edge_examples :
    GindikinKarpelevich.adelicSL2IntertwiningScalar 2 =
        EdgeExamples.sl2CompletedScattering 2 ∧
      GindikinKarpelevich.adelicSL2IntertwiningScalar 2 ≠ 0 ∧
      padicSphericalWhittakerIntegral ⟨2, Nat.prime_two⟩ 1 = (3 : ℂ) / 4 ∧
      (∃ f : Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ) → ℂ,
        f ≠ 0 ∧
          @ConstantTerm.IsParabolicCuspidal ℤ ℚ _ _ _ _ _ 2 borelBlockPartitionTwo ⊤
            ConstantTerm.adelicTwoPointCosetMeasure f) ∧
      ConstantTerm.IsMeromorphicUnitaryFamily (ConstantTerm.cayleyPoleSet 1)
        (ConstantTerm.weylSwapCayleyOp 1) ∧
      ‖EdgeExamples.sl2CompletedScattering Complex.I‖ = 1 ∧
      riemannZeta (1 + Complex.I) ≠ 0 ∧
      EdgeExamples.siegelTwoStepDenominator EdgeExamples.chi8Complex
        EdgeExamples.chi8PrimeComplex 0 ≠ 0 ∧
      EdgeExamples.siegelTwoStepDenominator EdgeExamples.chi8Complex
        EdgeExamples.chi8PrimeComplex Complex.I ≠ 0 := by
  have hs2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hnormI : ‖EdgeExamples.sl2CompletedScattering (Complex.I * ((1 : ℝ) : ℂ))‖ = 1 :=
    EdgeExamples.norm_sl2CompletedScattering_imagAxis one_ne_zero
  have hzetaI : riemannZeta (1 + Complex.I * ((1 : ℝ) : ℂ)) ≠ 0 :=
    EdgeExamples.riemannZeta_one_add_imagAxis_ne_zero 1
  have hsiegI : EdgeExamples.siegelTwoStepDenominator EdgeExamples.chi8Complex
      EdgeExamples.chi8PrimeComplex (Complex.I * ((1 : ℝ) : ℂ)) ≠ 0 :=
    EdgeExamples.chi8_siegel_regular_nonvanishing_witness.2.2 1
  simp only [Complex.ofReal_one, mul_one] at hnormI hzetaI hsiegI
  exact ⟨adelicSL2_intertwining_and_edge_synthesis.1 2 hs2,
    GindikinKarpelevich.adelicSL2IntertwiningScalar_ne_zero hs2,
    padicSphericalWhittakerIntegral_two_one,
    ConstantTerm.exists_isParabolicCuspidal_witness.2.1,
    ConstantTerm.isMeromorphicUnitaryFamily_weylSwapCayleyOp_one,
    hnormI, hzetaI,
    EdgeExamples.chi8_siegel_regular_nonvanishing_witness.2.1,
    hsiegI⟩

end AutomorphicForm.LanglandsShahidi

end
