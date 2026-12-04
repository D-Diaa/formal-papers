module

public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.MatrixCoefficientIsolation
public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.SupercuspidalDiscreteIsolation
public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.TwistedIntertwiningTrace
public import PaperLib.RepresentationTheory.Reductive.TwistedTrace.WhittakerThetaNormalization

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simple Twisted Spectral Trace Formula and Lefschetz / Matrix-Coefficient Packet Isolation

This primary entry module unifies the four foundational leaves of
`PaperLib/RepresentationTheory/Reductive/TwistedTrace/` into the simple twisted spectral
trace formula paired with Deligne–Kazhdan / Labesse test functions, canonical Whittaker
normalization, Kottwitz–Clozel Euler–Poincaré Lefschetz functions, and unramified Hecke / Satake
packet isolation.

All declarations reside in `namespace PaperLib.RepresentationTheory.TwistedTrace` in
accordance with repository namespace hygiene and compile strictly from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `axiom`, or megatheorems.

## Main declarations

- `simpleTwistedSpectralTrace_kernel_eq_cuspidal_tsum`:
  Pairs the Mercer / Duflo–Labesse diagonal kernel trace on $L^2(X, \mu)$ with cuspidal
  annihilation of the Eisenstein orthogonal complement and orthogonal $\theta$-stable spectral
  decomposition, proving
  $\int_X \int_X \overline{K_1(z, x)} K_2(z, x)\,\mathrm{d}\mu(z)\,\mathrm{d}\mu(x) =
  \mathrm{Tr}(R_\theta(\phi)) = \sum'_{\pi : \pi^\theta = \pi}
  \mathrm{Tr}_{H_\pi}((R \circ I_\theta)|_{H_\pi})$.
- `simpleTwistedSpectralTrace_factorized_whittaker`:
  Finite-spectrum twisted trace formula combining cuspidal restriction, $\theta$-stable block
  isolation, `operatorTrace_multiplicity_block`, `global_whittaker_factorization_scalar_eq_one`
  ($c_\pi = 1$), and `operatorTrace_sphericalProj_comp_eq_one` (unramified spherical trace $= 1$).
- `twistedSpectralTrace_packet_isolation`, `twistedSpectralTrace_packet_isolation_distinct`:
  Unramified Hecke spectral separation outside a finite bad set $S$, equating near-equivalence
  packet-summed twisted trace weights and isolating individual Satake families.
- `twistedSpectralTrace_satake_isolation`:
  Transfer of packet isolation across the Satake isomorphism `HeckeCosetModule.satakeAlgHomEquiv`.
- `twistedSpectralTrace_pseudocoeff_isolation`:
  Insertion of a formal-degree matrix-coefficient pseudocoefficient $f_{\sigma, v}$ at a place
  $v_1$, isolating the single local isomorphism class $\pi_{v_1} \cong \sigma$ on the spectral
  side.
- `twistedSpectralTrace_eulerPoincare_lefschetz`:
  Insertion of a Kottwitz–Clozel Euler–Poincaré function $f_{\mathrm{EP}}$, weighting the spectral
  side by alternating cohomological Lefschetz traces.

## References

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, 1989.
- R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque 255, 1999.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257, 1999;
  *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace Formula*,
  Int. Press, 2011.
- C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
  Mem. Amer. Math. Soc. 235 (2015).
-/

public section

open MeasureTheory TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace HeckeCosetModule

namespace PaperLib.RepresentationTheory.TwistedTrace

/-! ### 1. Simple Twisted Spectral Trace Formula -/

section SimpleTwistedTrace

/-- **Simple twisted spectral trace formula (kernel-to-cuspidal decomposition)**:
On a $\sigma$-finite measure space $(X, \mu)$, let
$R_\theta = R \circ I_\theta = S_1^\dagger \circ S_2$ be represented by a product of $L^2$-kernel
operators $S_1, S_2$ with kernels $K_1, K_2$. If $R$ and $I_\theta$ preserve the closed cuspidal
subspace $H_{\mathrm{cusp}} \le L^2(X, \mu)$, $R_\theta$ annihilates the Eisenstein orthogonal
complement $H_{\mathrm{cusp}}^\perp$, and $H_{\mathrm{cusp}}$ decomposes orthogonally into
closed components $\{V_\pi\}_{\pi \in \iota}$ preserved by $R$ and permuted by $I_\theta$ via
$\sigma : \iota \simeq \iota$, then $R_\theta$ is trace-class and its diagonal kernel integral
equals the $\theta$-stable cuspidal spectral sum. -/
theorem simpleTwistedSpectralTrace_kernel_eq_cuspidal_tsum
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {S₁ S₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K₁ K₂ : X → X → ℂ}
    (h₁ : HasL2Kernel S₁ K₁) (h₂ : HasL2Kernel S₂ K₂)
    (Hcusp : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace Hcusp]
    {R Iθ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hfac : R.comp Iθ = ContinuousLinearMap.adjoint S₁ ∘L S₂)
    (hR_cusp : ∀ v ∈ Hcusp, R v ∈ Hcusp)
    (hI_cusp : ∀ v ∈ Hcusp, Iθ v ∈ Hcusp)
    (hEis : ∀ v ∈ Hcuspᗮ, (R.comp Iθ) v = 0)
    {ι : Type*} {V : ι → Submodule ℂ Hcusp} [∀ π, CompleteSpace (V π)]
    (hOrtho : OrthogonalFamily ℂ (fun π ↦ V π) (fun π ↦ (V π).subtypeₗᵢ))
    (hSpan : (⨆ π, V π).topologicalClosure = ⊤)
    (σ : ι ≃ ι)
    (hR_block : ∀ π, ∀ v ∈ V π, (R.restrict hR_cusp) v ∈ V π)
    (hI_block : ∀ π, ∀ v ∈ V π, (Iθ.restrict hI_cusp) v ∈ V (σ π)) :
    (R.comp Iθ) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule ∧
    ∫ x, (∫ z, starRingEnd ℂ (K₁ z x) * K₂ z x ∂μ) ∂μ = hilbertOperatorTrace (R.comp Iθ) ∧
    hilbertOperatorTrace (R.comp Iθ) =
      ∑' π : {π : ι // σ π = π},
        hilbertOperatorTrace (((R.restrict hR_cusp).comp (Iθ.restrict hI_cusp)).restrict
          (p := V π.1) (q := V π.1)
          (fun v hv ↦ by
            have hm : ((R.restrict hR_cusp).comp (Iθ.restrict hI_cusp)) v ∈ V (σ π.1) :=
              hR_block (σ π.1) _ (hI_block π.1 v hv)
            rwa [π.2] at hm)) := by
  have hmercer := h₁.operatorTrace_adjoint_comp_eq_integral_diagonal h₂
  have hT_tc : (R.comp Iθ) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule := by
    rw [hfac]
    exact hmercer.1
  have hRI_cusp : ∀ v ∈ Hcusp, (R.comp Iθ) v ∈ Hcusp := fun v hv ↦ hR_cusp _ (hI_cusp v hv)
  have hrestrict_eq :
      (R.comp Iθ).restrict hRI_cusp = (R.restrict hR_cusp).comp (Iθ.restrict hI_cusp) := by
    ext v
    rfl
  have hcusp_tc : ((R.restrict hR_cusp).comp (Iθ.restrict hI_cusp)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge Hcusp Hcusp).finiteSubmodule := by
    rw [← hrestrict_eq]
    exact restrict_mem_traceClass Hcusp hT_tc hRI_cusp
  refine ⟨hT_tc, ?_, ?_⟩
  · rw [hfac]
    exact hmercer.2.symm
  · rw [operatorTrace_eq_restrict_cusp_of_annihilates_eis Hcusp hT_tc hRI_cusp hEis,
      hrestrict_eq]
    exact operatorTrace_twisted_eq_tsum_fixed hOrtho hSpan σ hcusp_tc hR_block hI_block

/-- **Simple twisted spectral trace formula with multiplicities and Whittaker-normalized local
factorization**: On a Hilbert space $H = H_{\mathrm{cusp}} \oplus H_{\mathrm{cusp}}^\perp$ with
a finite orthogonal decomposition of $H_{\mathrm{cusp}}$ into isotypic blocks $V_\pi$
($\pi \in \iota$) preserved by $R$ and permuted by $I_\theta$ via $\sigma : \iota \simeq \iota$,
suppose each $\theta$-stable block ($\sigma(\pi) = \pi$) decomposes orthogonally into $m(\pi)$
isometric copies of a model Hilbert space $(W_\pi, A_\pi)$ via
$U_{\pi, j} : W_\pi \simeq V_{\pi, j}$ with $(R \circ I_\theta)|_{V_\pi}$ acting diagonally as
$A_\pi$, and suppose $\mathrm{Tr}_{W_\pi}(A_\pi)$ factors as the product of:
1. the global Whittaker normalization scalar $c_\pi$ attached to a factorizable Whittaker function
   $W_{\mathrm{glob}, \pi}(g) = \prod_{v \in S_{\mathrm{Whitt}}} W_{\mathrm{loc}, \pi, v}(g_v)$
   with $(I_\theta W_{\mathrm{glob}, \pi})(g) = W_{\mathrm{glob}, \pi}(\theta g) =
   c_\pi \prod_{v \in S_{\mathrm{Whitt}}} (A^W(\theta_v) W_{\mathrm{loc}, \pi, v})(g_v)$
   nonvanishing at some $g_0$,
2. the ramified local trace product $\prod_{v \in S} t_v(\pi)$,
3. the unramified Hecke eigenvalue product $\prod_{v \in T} \chi_{\pi, v}(h_v)$, and
4. the unramified spherical projector traces $\prod_{v \in U_{\mathrm{sph}}}
   \mathrm{Tr}(P_{w_{0, \pi, v}} \circ A_{\mathrm{sph}, \pi, v})$ for unit spherical vectors
   $w_{0, \pi, v}$ fixed by $A_{\mathrm{sph}, \pi, v}$.
Then `operatorTrace_multiplicity_block`, `global_whittaker_factorization_scalar_eq_one`, and
`operatorTrace_sphericalProj_comp_eq_one` eliminate $c_\pi = 1$ and the spherical traces $= 1$,
giving
$\mathrm{Tr}_H(R \circ I_\theta) = \sum_{\pi : \sigma(\pi) = \pi} m(\pi)
\left(\prod_{v \in S} t_v(\pi)\right) \left(\prod_{v \in T} \chi_{\pi, v}(h_v)\right)$. -/
theorem simpleTwistedSpectralTrace_factorized_whittaker
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Hcusp : Submodule ℂ H) [CompleteSpace Hcusp]
    {R Iθ : H →L[ℂ] H}
    (hT : (R.comp Iθ) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hR_cusp : ∀ v ∈ Hcusp, R v ∈ Hcusp)
    (hI_cusp : ∀ v ∈ Hcusp, Iθ v ∈ Hcusp)
    (hEis : ∀ v ∈ Hcuspᗮ, (R.comp Iθ) v = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Submodule ℂ Hcusp} [∀ π, CompleteSpace (V π)]
    (hOrtho : OrthogonalFamily ℂ (fun π ↦ V π) (fun π ↦ (V π).subtypeₗᵢ))
    (hSpan : (⨆ π, V π).topologicalClosure = ⊤)
    (σ : ι ≃ ι)
    (hR_block : ∀ π, ∀ v ∈ V π, (R.restrict hR_cusp) v ∈ V π)
    (hI_block : ∀ π, ∀ v ∈ V π, (Iθ.restrict hI_cusp) v ∈ V (σ π))
    (m : ι → ℕ)
    {W : ι → Type*} [∀ π, NormedAddCommGroup (W π)]
    [∀ π, InnerProductSpace ℂ (W π)] [∀ π, CompleteSpace (W π)]
    (VCopy : ∀ π, Fin (m π) → Submodule ℂ (V π)) [∀ π j, CompleteSpace (VCopy π j)]
    (hCopyOrtho : ∀ π, σ π = π →
      OrthogonalFamily ℂ (fun j ↦ VCopy π j) (fun j ↦ (VCopy π j).subtypeₗᵢ))
    (hCopySpan : ∀ π, σ π = π → (⨆ j, VCopy π j).topologicalClosure = ⊤)
    (UCopy : ∀ π, ∀ j : Fin (m π), W π ≃ₗᵢ[ℂ] VCopy π j)
    (A : ∀ π, W π →L[ℂ] W π)
    (hA_tc : ∀ π, σ π = π →
      A π ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (W π) (W π)).finiteSubmodule)
    (hdiag : ∀ π, σ π = π → ∀ (j : Fin (m π)) (w : W π),
      compressSubmodule (V π) ((R.restrict hR_cusp).comp (Iθ.restrict hI_cusp))
          ((UCopy π j w : VCopy π j) : V π) =
        ((UCopy π j (A π w) : VCopy π j) : V π))
    {Places : Type*} {G : Places → Type*} [∀ v, Group (G v)]
    {HeckeAlg : Places → Type*}
    [∀ v, Semiring (HeckeAlg v)] [∀ v, Algebra ℂ (HeckeAlg v)]
    (S T S_whitt U_sph : Finset Places)
    (θ_loc : ∀ v, MulAut (G v))
    (W_loc : ι → ∀ v, G v → ℂ)
    (W_glob IθW : ι → (∀ v, G v) → ℂ)
    (cπ : ι → ℂ)
    (hW_fact : ∀ π, σ π = π → ∀ g : ∀ v, G v,
      W_glob π g = ∏ v ∈ S_whitt, W_loc π v (g v))
    (hW_glob : ∀ π, σ π = π → ∀ g : ∀ v, G v,
      IθW π g = W_glob π (fun v ↦ θ_loc v (g v)))
    (hW_loc : ∀ π, σ π = π → ∀ g : ∀ v, G v,
      IθW π g = cπ π * ∏ v ∈ S_whitt, whittakerThetaIntertwiner (θ_loc v) (W_loc π v) (g v))
    (hW_ne : ∀ π, σ π = π → ∃ g₀ : ∀ v, G v, W_glob π (fun v ↦ θ_loc v (g₀ v)) ≠ 0)
    {H_sph : ι → Places → Type*}
    [∀ π v, NormedAddCommGroup (H_sph π v)]
    [∀ π v, InnerProductSpace ℂ (H_sph π v)]
    [∀ π v, CompleteSpace (H_sph π v)]
    (w₀ : ∀ π v, H_sph π v)
    (A_sph : ∀ π v, H_sph π v →L[ℂ] H_sph π v)
    (hw₀_norm : ∀ π, σ π = π → ∀ v ∈ U_sph, ‖w₀ π v‖ = 1)
    (hA_sph_fix : ∀ π, σ π = π → ∀ v ∈ U_sph, A_sph π v (w₀ π v) = w₀ π v)
    (localRamifiedTrace : ι → Places → ℂ)
    (unramChar : ι → ∀ v, HeckeAlg v →ₐ[ℂ] ℂ)
    (hHecke : ∀ v, HeckeAlg v)
    (hA_fact : ∀ π, σ π = π →
      hilbertOperatorTrace (A π) =
        cπ π * (∏ v ∈ S, localRamifiedTrace π v) *
          heckeProdEval T (unramChar π) hHecke *
          ∏ v ∈ U_sph,
            hilbertOperatorTrace
              ((InnerProductSpace.rankOne ℂ (w₀ π v) (w₀ π v)).comp (A_sph π v))) :
    hilbertOperatorTrace (R.comp Iθ) =
      ∑ π ∈ Finset.univ.filter (fun π : ι ↦ σ π = π),
        (m π : ℂ) * (∏ v ∈ S, localRamifiedTrace π v) *
          heckeProdEval T (unramChar π) hHecke := by
  have hRI_cusp : ∀ v ∈ Hcusp, (R.comp Iθ) v ∈ Hcusp := fun v hv ↦ hR_cusp _ (hI_cusp v hv)
  have hrestrict_eq :
      (R.comp Iθ).restrict hRI_cusp = (R.restrict hR_cusp).comp (Iθ.restrict hI_cusp) := by
    ext v
    rfl
  have hcusp_tc : ((R.restrict hR_cusp).comp (Iθ.restrict hI_cusp)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge Hcusp Hcusp).finiteSubmodule := by
    rw [← hrestrict_eq]
    exact restrict_mem_traceClass Hcusp hT hRI_cusp
  rw [operatorTrace_eq_restrict_cusp_of_annihilates_eis Hcusp hT hRI_cusp hEis,
    hrestrict_eq, operatorTrace_twisted_eq_sum_fixed hOrtho hSpan σ hcusp_tc hR_block hI_block]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hfix : σ π = π := (Finset.mem_filter.1 hπ).2
  have hblock_tc := compressSubmodule_mem_traceClass (V π) hcusp_tc
  have hmult := operatorTrace_multiplicity_block (m π) (VCopy π) (hCopyOrtho π hfix)
    (hCopySpan π hfix) (UCopy π) hblock_tc (hA_tc π hfix) (hdiag π hfix)
  obtain ⟨g₀, hg₀⟩ := hW_ne π hfix
  have hcπ_one : cπ π = 1 := global_whittaker_factorization_scalar_eq_one S_whitt θ_loc
    (W_loc π) (W_glob π) (IθW π) (cπ π) (hW_fact π hfix) (hW_glob π hfix) (hW_loc π hfix) hg₀
  have hsph_one :
      (∏ v ∈ U_sph,
        hilbertOperatorTrace
          ((InnerProductSpace.rankOne ℂ (w₀ π v) (w₀ π v)).comp (A_sph π v))) = 1 :=
    Finset.prod_eq_one fun v hv ↦
      operatorTrace_sphericalProj_comp_eq_one (hw₀_norm π hfix v hv) (hA_sph_fix π hfix v hv)
  rw [hmult, hA_fact π hfix, hcπ_one, hsph_one]
  ring

end SimpleTwistedTrace

/-! ### 2. Twisted Spectral Packet Isolation via Hecke, Pseudocoefficients, and Euler–Poincaré -/

section PacketIsolation

/-- **Twisted spectral packet isolation**: If two finite $\theta$-stable spectral expansions
weighted by $c_1(i)$ and $c_2(i)$ agree for all finite unramified Hecke operator tuples outside
a finite bad set $S$, then for every $i_0 \in s$, the packet-summed weights over all $i \in s$
sharing the same unramified Hecke characters outside $S$ coincide. -/
theorem twistedSpectralTrace_packet_isolation
    {Places I : Type*} {HeckeAlg : Places → Type*}
    [∀ v, Semiring (HeckeAlg v)] [∀ v, Algebra ℂ (HeckeAlg v)]
    (S : Finset Places) (s : Finset I) (c₁ c₂ : I → ℂ)
    (χ : I → ∀ v, HeckeAlg v →ₐ[ℂ] ℂ)
    (heq : ∀ (T : Finset Places), Disjoint T S → ∀ (h : ∀ v, HeckeAlg v),
      ∑ i ∈ s, c₁ i * heckeProdEval T (χ i) h =
        ∑ i ∈ s, c₂ i * heckeProdEval T (χ i) h)
    (i₀ : I) (hi₀ : i₀ ∈ s) :
    let := Classical.decPred (fun i : I ↦ ∀ v ∉ S, χ i v = χ i₀ v)
    ∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v), c₁ i =
      ∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v), c₂ i := by
  classical
  have hzero : ∀ (T : Finset Places), Disjoint T S → ∀ (h : ∀ v, HeckeAlg v),
      ∑ i ∈ s, (c₁ i - c₂ i) * heckeProdEval T (χ i) h = 0 := by
    intro T hT h
    have hsub : (∑ i ∈ s, (c₁ i - c₂ i) * heckeProdEval T (χ i) h) =
        (∑ i ∈ s, c₁ i * heckeProdEval T (χ i) h) -
          (∑ i ∈ s, c₂ i * heckeProdEval T (χ i) h) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub, heq T hT h, sub_self]
  have hsep := spectral_separation_outside_S S s (fun i ↦ c₁ i - c₂ i) χ hzero i₀ hi₀
  have hsplit :
      (∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v), (c₁ i - c₂ i)) =
        (∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v), c₁ i) -
          (∑ i ∈ s.filter (fun i ↦ ∀ v ∉ S, χ i v = χ i₀ v), c₂ i) :=
    Finset.sum_sub_distrib _ _
  exact sub_eq_zero.1 (hsplit ▸ hsep)

/-- **Strong-multiplicity-one twisted spectral isolation**: When the unramified Hecke character
families outside $S$ are pairwise distinct across $s$, equality of the twisted spectral
distributions forces $c_1(i) = c_2(i)$ for every $i \in s$. -/
theorem twistedSpectralTrace_packet_isolation_distinct
    {Places I : Type*} {HeckeAlg : Places → Type*}
    [∀ v, Semiring (HeckeAlg v)] [∀ v, Algebra ℂ (HeckeAlg v)]
    (S : Finset Places) (s : Finset I) (c₁ c₂ : I → ℂ)
    (χ : I → ∀ v, HeckeAlg v →ₐ[ℂ] ℂ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, (∀ v ∉ S, χ i v = χ j v) → i = j)
    (heq : ∀ (T : Finset Places), Disjoint T S → ∀ (h : ∀ v, HeckeAlg v),
      ∑ i ∈ s, c₁ i * heckeProdEval T (χ i) h =
        ∑ i ∈ s, c₂ i * heckeProdEval T (χ i) h) :
    ∀ i ∈ s, c₁ i = c₂ i := by
  intro i hi
  have hzero : ∀ (T : Finset Places), Disjoint T S → ∀ (h : ∀ v, HeckeAlg v),
      ∑ j ∈ s, (c₁ j - c₂ j) * heckeProdEval T (χ j) h = 0 := by
    intro T hT h
    have hsub : (∑ j ∈ s, (c₁ j - c₂ j) * heckeProdEval T (χ j) h) =
        (∑ j ∈ s, c₁ j * heckeProdEval T (χ j) h) -
          (∑ j ∈ s, c₂ j * heckeProdEval T (χ j) h) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsub, heq T hT h, sub_self]
  exact sub_eq_zero.1
    (spectral_separation_outside_S_of_pairwise_distinct S s (fun j ↦ c₁ j - c₂ j) χ
      hdist hzero i hi)

/-- **Satake-parameter twisted packet isolation**: Transfer of
`twistedSpectralTrace_packet_isolation` across the Satake isomorphism
`HeckeCosetModule.satakeAlgHomEquiv` for Weyl-invariant Laurent algebras. -/
theorem twistedSpectralTrace_satake_isolation
    {Places I : Type*}
    {G : Places → Type*} [∀ v, Group (G v)]
    {K : ∀ v, Subgroup (G v)}
    [∀ v, IsHeckeTriple (⊤ : Submonoid (G v)) (K v) (K v)]
    {W : Places → Type*} [∀ v, Group (W v)]
    {Λ : Places → Type*} [∀ v, Monoid (Λ v)] [∀ v, MulDistribMulAction (W v) (Λ v)]
    (satakeEquiv : ∀ v,
      𝕋 (⊤ : Submonoid (G v)) (K v) ℂ ≃ₐ[ℂ] HeckeCosetModule.wInvariantSubalgebra (W v) ℂ (Λ v))
    (S : Finset Places) (s : Finset I) (c₁ c₂ : I → ℂ)
    (θ : I → ∀ v, HeckeCosetModule.wInvariantSubalgebra (W v) ℂ (Λ v) →ₐ[ℂ] ℂ)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, (∀ v ∉ S, θ i v = θ j v) → i = j)
    (heq : ∀ (T : Finset Places), Disjoint T S →
      ∀ (h : ∀ v, 𝕋 (⊤ : Submonoid (G v)) (K v) ℂ),
        ∑ i ∈ s, c₁ i * heckeProdEval T
            (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (satakeEquiv v) (θ i v)) h =
        ∑ i ∈ s, c₂ i * heckeProdEval T
            (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (satakeEquiv v) (θ i v)) h) :
    ∀ i ∈ s, c₁ i = c₂ i := by
  intro i hi
  have hzero : ∀ (T : Finset Places), Disjoint T S →
      ∀ (h : ∀ v, 𝕋 (⊤ : Submonoid (G v)) (K v) ℂ),
        ∑ j ∈ s, (c₁ j - c₂ j) * heckeProdEval T
            (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (satakeEquiv v) (θ j v)) h = 0 := by
    intro T hT h
    have hsub :
        (∑ j ∈ s, (c₁ j - c₂ j) * heckeProdEval T
            (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (satakeEquiv v) (θ j v)) h) =
        (∑ j ∈ s, c₁ j * heckeProdEval T
            (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (satakeEquiv v) (θ j v)) h) -
        (∑ j ∈ s, c₂ j * heckeProdEval T
            (fun v ↦ HeckeCosetModule.satakeAlgHomEquiv ℂ (satakeEquiv v) (θ j v)) h) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsub, heq T hT h, sub_self]
  exact sub_eq_zero.1
    (spectral_separation_satake_of_pairwise_distinct satakeEquiv S s (fun j ↦ c₁ j - c₂ j)
      θ hdist hzero i hi)

/-- **Local pseudocoefficient spectral isolation**: Inserting a formal-degree matrix-coefficient
pseudocoefficient $f_{\sigma, v_0}$ at a local place $v_1$ into a finite spectral sum weighted by
$w(\pi) \cdot \mathrm{Tr}(\pi_{v_1}(f_{\sigma, v_0}))$ isolates precisely the single local
representation $\pi_{v_1} = \sigma_{i_0}$ with coefficient $w(i_0)$. -/
theorem twistedSpectralTrace_pseudocoeff_isolation
    {G : Type*} [Group G] [MeasurableSpace G] {μG : Measure G}
    {I : Type*} (s : Finset I)
    {H : I → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (ρ : ∀ i : I, G →* (H i ≃ₗᵢ[ℂ] H i))
    (i₀ : I) (hi₀ : i₀ ∈ s) {d : ℝ} {v : H i₀} (hv : ‖v‖ = 1)
    (hdeg : HasFormalDegree μG (ρ i₀) d)
    (horth : ∀ i : I, i ≠ i₀ → AreMatrixCoeffOrthogonal μG (ρ i₀) (ρ i))
    (htest : ∀ i : I, IsIntegrableUnitaryTest μG (ρ i)
      (matrixCoeffPseudocoeff d (ρ i₀) v))
    (w : I → ℂ) :
    ∑ i ∈ s, w i *
        hilbertOperatorTrace (integratedUnitaryCLM μG (ρ i)
          (matrixCoeffPseudocoeff d (ρ i₀) v)) =
      w i₀ := by
  classical
  have hpseudo := isTemperedPseudocoeff_matrixCoeffPseudocoeff ρ i₀ hv hdeg horth htest
  rw [Finset.sum_eq_single i₀]
  · simp [hpseudo.operatorTrace_eq_ite i₀]
  · intro i _ hne
    simp [hpseudo.operatorTrace_eq_ite i, hne]
  · intro hnot
    exact False.elim (hnot hi₀)

/-- **Kottwitz–Clozel Euler–Poincaré twisted Lefschetz identity**: When a finite spectral sum
evaluates the alternating chain trace $\sum_q (-1)^q \mathrm{Tr}(A_\pi^q)$ of a cochain
endomorphism $A_\pi^\bullet$ on each finite-dimensional cochain complex $C_\pi^\bullet$, the
spectral sum equals the weighted sum of alternating cohomological Lefschetz traces
$\sum_q (-1)^q \mathrm{Tr}(H^q(A_\pi))$. -/
theorem twistedSpectralTrace_eulerPoincare_lefschetz
    {I : Type*} (s : Finset I) (N : ℕ)
    (C : I → Fin (N + 1) → Type*)
    [∀ i q, AddCommGroup (C i q)] [∀ i q, Module ℂ (C i q)]
    [∀ i q, FiniteDimensional ℂ (C i q)]
    (d : ∀ i, ∀ q : Fin N, C i q.castSucc →ₗ[ℂ] C i q.succ)
    (hd : ∀ i, ∀ q : Fin (N + 1), cochainCoboundaries (d i) q ≤ cochainCocycles (d i) q)
    (A : ∀ i, ∀ q : Fin (N + 1), C i q →ₗ[ℂ] C i q)
    (hA : ∀ i, IsCochainEndo (d i) (A i))
    (w : I → ℂ) :
    ∑ i ∈ s, w i *
        (∑ q : Fin (N + 1), (-1 : ℂ) ^ (q : ℕ) * LinearMap.trace ℂ (C i q) (A i q)) =
      ∑ i ∈ s, w i *
        (∑ q : Fin (N + 1), (-1 : ℂ) ^ (q : ℕ) *
          LinearMap.trace ℂ (cochainCohomology (d i) q) (cochainCohomologyMap (hA i) q)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alternating_trace_eq_cohomology (hd i) (hA i)]

end PacketIsolation

/-! ### 3. End-to-End Instantiated Non-Vacuity Witnesses -/

section Witnesses

private lemma memLp_fin5_count (f : Fin 5 → ℂ) :
    MemLp f 2 (Measure.count : Measure (Fin 5)) :=
  MemLp.of_discrete

private noncomputable def lpFin5BasisVec (i : Fin 5) :
    Lp ℂ 2 (Measure.count : Measure (Fin 5)) :=
  (memLp_fin5_count (fun x : Fin 5 ↦ if x = i then (1 : ℂ) else 0)).toLp _

private lemma lpFin5BasisVec_apply (i x : Fin 5) :
    (lpFin5BasisVec i : Fin 5 → ℂ) x = if x = i then (1 : ℂ) else 0 := by
  have h := (memLp_fin5_count (fun y : Fin 5 ↦ if y = i then (1 : ℂ) else 0)).coeFn_toLp
  exact (Measure.ae_count_iff.1 h) x

private lemma lpFin5_inner_basisVec (i : Fin 5)
    (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) :
    ⟪lpFin5BasisVec i, f⟫_ℂ = (f : Fin 5 → ℂ) i := by
  rw [L2.inner_def, integral_fintype Integrable.of_finite]
  simp only [Measure.real, lpFin5BasisVec_apply, RCLike.inner_apply]
  have h1 : ∀ x : Fin 5, (Measure.count ({x} : Set (Fin 5))).toReal = 1 := fun x ↦ by
    simp
  simp_rw [h1, one_smul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hxi
    simp [hxi]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

private noncomputable def lpFin5Basis :
    OrthonormalBasis (Fin 5) ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 5))) := by
  have horth : Orthonormal ℂ lpFin5BasisVec := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lpFin5_inner_basisVec, lpFin5BasisVec_apply, eq_comm]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range lpFin5BasisVec) := by
    intro f _
    have hEq : f = ∑ i : Fin 5, ((f : Fin 5 → ℂ) i) • lpFin5BasisVec i := by
      apply Lp.ext
      change ∀ᵐ x ∂(Measure.count : Measure (Fin 5)), _
      rw [Measure.ae_count_iff]
      intro x
      have hsum : ∀ (s : Finset (Fin 5)),
          ((∑ i ∈ s, ((f : Fin 5 → ℂ) i) • lpFin5BasisVec i :
            Lp ℂ 2 (Measure.count : Measure (Fin 5))) : Fin 5 → ℂ) x =
          ∑ i ∈ s, ((f : Fin 5 → ℂ) i) * (if x = i then (1 : ℂ) else 0) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          have h0 : ((0 : Lp ℂ 2 (Measure.count : Measure (Fin 5))) : Fin 5 → ℂ) x = 0 :=
            (Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ 2 (Measure.count : Measure (Fin 5)))) x
          rw [Finset.sum_empty, Finset.sum_empty, h0]
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd := (Measure.ae_count_iff.1
            (Lp.coeFn_add (((f : Fin 5 → ℂ) a) • lpFin5BasisVec a)
              (∑ i ∈ t, ((f : Fin 5 → ℂ) i) • lpFin5BasisVec i))) x
          have hsm := (Measure.ae_count_iff.1
            (Lp.coeFn_smul ((f : Fin 5 → ℂ) a) (lpFin5BasisVec a))) x
          rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, lpFin5BasisVec_apply, ih]
      rw [hsum Finset.univ]
      simp
    rw [hEq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact OrthonormalBasis.mk horth hspan

private lemma lpFin5_finiteDimensional :
    FiniteDimensional ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 5))) :=
  lpFin5Basis.repr.toLinearEquiv.symm.finiteDimensional

private noncomputable def lpFin5Coord (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) (i : Fin 5) :
    ℂ :=
  (lpFin5Basis.repr f).ofLp i

private lemma lpFin5Coord_eq_coeFn (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) (i : Fin 5) :
    lpFin5Coord f i = (f : Fin 5 → ℂ) i := by
  have h1 : (lpFin5Basis.repr f).ofLp i = ⟪lpFin5Basis i, f⟫_ℂ :=
    OrthonormalBasis.repr_apply_apply lpFin5Basis f i
  have h2 : lpFin5Basis i = lpFin5BasisVec i := by simp [lpFin5Basis]
  rw [lpFin5Coord, h1, h2, lpFin5_inner_basisVec]

private lemma lpFin5Coord_add (f g : Lp ℂ 2 (Measure.count : Measure (Fin 5))) (i : Fin 5) :
    lpFin5Coord (f + g) i = lpFin5Coord f i + lpFin5Coord g i := by
  simp only [lpFin5Coord, map_add]
  rfl

private lemma lpFin5Coord_zero (i : Fin 5) :
    lpFin5Coord 0 i = 0 := by
  simp only [lpFin5Coord, map_zero]
  rfl

private lemma lpFin5Coord_smul (c : ℂ) (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) (i : Fin 5) :
    lpFin5Coord (c • f) i = c * lpFin5Coord f i := by
  simp only [lpFin5Coord, map_smul]
  rfl

private lemma lpFin5Coord_basisVec (j i : Fin 5) :
    lpFin5Coord (lpFin5BasisVec j) i = if i = j then 1 else 0 := by
  rw [lpFin5Coord_eq_coeFn, lpFin5BasisVec_apply]

private lemma lpFin5_ext_coord {f g : Lp ℂ 2 (Measure.count : Measure (Fin 5))}
    (h : ∀ i : Fin 5, lpFin5Coord f i = lpFin5Coord g i) : f = g := by
  apply lpFin5Basis.repr.injective
  ext i
  exact h i

private lemma lpFin5_inner_coord (f g : Lp ℂ 2 (Measure.count : Measure (Fin 5))) :
    ⟪f, g⟫_ℂ = ∑ i : Fin 5, lpFin5Coord g i * starRingEnd ℂ (lpFin5Coord f i) := by
  rw [← lpFin5Basis.repr.inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

private noncomputable def lpFin5MkOp
    (L : EuclideanSpace ℂ (Fin 5) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5)) :
    Lp ℂ 2 (Measure.count : Measure (Fin 5)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin 5)) :=
  lpFin5Basis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (L.toContinuousLinearMap.comp lpFin5Basis.repr.toLinearIsometry.toContinuousLinearMap)

private lemma lpFin5Coord_mkOp
    (L : EuclideanSpace ℂ (Fin 5) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5))
    (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) (z : Fin 5) :
    lpFin5Coord (lpFin5MkOp L f) z = (L (lpFin5Basis.repr f)).ofLp z := by
  simp [lpFin5Coord, lpFin5MkOp]

private lemma lpFin5_hasL2Kernel_of_matrix
    (S : Lp ℂ 2 (Measure.count : Measure (Fin 5)) →L[ℂ]
      Lp ℂ 2 (Measure.count : Measure (Fin 5)))
    (K : Fin 5 → Fin 5 → ℂ)
    (hact : ∀ (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) (z : Fin 5),
      lpFin5Coord (S f) z = ∑ x : Fin 5, K z x * lpFin5Coord f x) :
    HasL2Kernel S K := by
  rw [hasL2Kernel_def]
  refine ⟨MemLp.of_discrete, fun f ↦ ?_⟩
  rw [Measure.ae_count_iff]
  intro z
  rw [← lpFin5Coord_eq_coeFn, hact f z, integral_fintype Integrable.of_finite]
  have h1 : ∀ x : Fin 5, (Measure.count ({x} : Set (Fin 5))).toReal = 1 := fun x ↦ by simp
  simp only [Measure.real, h1, one_smul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [lpFin5Coord_eq_coeFn]

private noncomputable def lpFin5Hcusp :
    Submodule ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 5))) where
  carrier := {f | lpFin5Coord f 4 = 0}
  add_mem' {a b} ha hb := by
    change lpFin5Coord (a + b) 4 = 0
    rw [lpFin5Coord_add, ha, hb, add_zero]
  zero_mem' := lpFin5Coord_zero 4
  smul_mem' c {a} ha := by
    change lpFin5Coord (c • a) 4 = 0
    rw [lpFin5Coord_smul, ha, mul_zero]

private noncomputable def lpFin5V : Fin 3 → Submodule ℂ lpFin5Hcusp
  | 0 =>
    { carrier := {u | lpFin5Coord u.1 2 = 0 ∧ lpFin5Coord u.1 3 = 0}
      add_mem' := fun {a b} ha hb ↦
        ⟨by change lpFin5Coord (a.1 + b.1) 2 = 0; rw [lpFin5Coord_add, ha.1, hb.1, add_zero],
         by change lpFin5Coord (a.1 + b.1) 3 = 0; rw [lpFin5Coord_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨lpFin5Coord_zero 2, lpFin5Coord_zero 3⟩
      smul_mem' := fun c {a} ha ↦
        ⟨by change lpFin5Coord (c • a.1) 2 = 0; rw [lpFin5Coord_smul, ha.1, mul_zero],
         by change lpFin5Coord (c • a.1) 3 = 0; rw [lpFin5Coord_smul, ha.2, mul_zero]⟩ }
  | 1 =>
    { carrier := {u | lpFin5Coord u.1 0 = 0 ∧ lpFin5Coord u.1 1 = 0 ∧ lpFin5Coord u.1 3 = 0}
      add_mem' := fun {a b} ha hb ↦
        ⟨by change lpFin5Coord (a.1 + b.1) 0 = 0; rw [lpFin5Coord_add, ha.1, hb.1, add_zero],
         by change lpFin5Coord (a.1 + b.1) 1 = 0; rw [lpFin5Coord_add, ha.2.1, hb.2.1, add_zero],
         by change lpFin5Coord (a.1 + b.1) 3 = 0; rw [lpFin5Coord_add, ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨lpFin5Coord_zero 0, lpFin5Coord_zero 1, lpFin5Coord_zero 3⟩
      smul_mem' := fun c {a} ha ↦
        ⟨by change lpFin5Coord (c • a.1) 0 = 0; rw [lpFin5Coord_smul, ha.1, mul_zero],
         by change lpFin5Coord (c • a.1) 1 = 0; rw [lpFin5Coord_smul, ha.2.1, mul_zero],
         by change lpFin5Coord (c • a.1) 3 = 0; rw [lpFin5Coord_smul, ha.2.2, mul_zero]⟩ }
  | 2 =>
    { carrier := {u | lpFin5Coord u.1 0 = 0 ∧ lpFin5Coord u.1 1 = 0 ∧ lpFin5Coord u.1 2 = 0}
      add_mem' := fun {a b} ha hb ↦
        ⟨by change lpFin5Coord (a.1 + b.1) 0 = 0; rw [lpFin5Coord_add, ha.1, hb.1, add_zero],
         by change lpFin5Coord (a.1 + b.1) 1 = 0; rw [lpFin5Coord_add, ha.2.1, hb.2.1, add_zero],
         by change lpFin5Coord (a.1 + b.1) 2 = 0; rw [lpFin5Coord_add, ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨lpFin5Coord_zero 0, lpFin5Coord_zero 1, lpFin5Coord_zero 2⟩
      smul_mem' := fun c {a} ha ↦
        ⟨by change lpFin5Coord (c • a.1) 0 = 0; rw [lpFin5Coord_smul, ha.1, mul_zero],
         by change lpFin5Coord (c • a.1) 1 = 0; rw [lpFin5Coord_smul, ha.2.1, mul_zero],
         by change lpFin5Coord (c • a.1) 2 = 0; rw [lpFin5Coord_smul, ha.2.2, mul_zero]⟩ }

private noncomputable def lpFin5VCopy :
    ∀ π : Fin 3, Fin (if π = 0 then 2 else 0) → Submodule ℂ (lpFin5V π)
  | 0, j =>
    if j.1 = 0 then
      { carrier := {w | lpFin5Coord w.1.1 1 = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change lpFin5Coord (a.1.1 + b.1.1) 1 = 0
          rw [lpFin5Coord_add, ha, hb, add_zero]
        zero_mem' := lpFin5Coord_zero 1
        smul_mem' := fun c {a} ha ↦ by
          change lpFin5Coord (c • a.1.1) 1 = 0
          rw [lpFin5Coord_smul, ha, mul_zero] }
    else
      { carrier := {w | lpFin5Coord w.1.1 0 = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change lpFin5Coord (a.1.1 + b.1.1) 0 = 0
          rw [lpFin5Coord_add, ha, hb, add_zero]
        zero_mem' := lpFin5Coord_zero 0
        smul_mem' := fun c {a} ha ↦ by
          change lpFin5Coord (c • a.1.1) 0 = 0
          rw [lpFin5Coord_smul, ha, mul_zero] }
  | 1, j => Fin.elim0 j
  | 2, j => Fin.elim0 j

private noncomputable def lpFin5UCopy :
    ∀ π : Fin 3, ∀ j : Fin (if π = 0 then 2 else 0), ℂ ≃ₗᵢ[ℂ] lpFin5VCopy π j
  | 0, j =>
    if hj : j.1 = 0 then
      { toFun := fun c ↦
          ⟨⟨⟨c • lpFin5BasisVec 0, by
              change lpFin5Coord (c • lpFin5BasisVec 0) 4 = 0
              rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩,
            ⟨by change lpFin5Coord (c • lpFin5BasisVec 0) 2 = 0
                rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp,
             by change lpFin5Coord (c • lpFin5BasisVec 0) 3 = 0
                rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩⟩,
           by simp only [lpFin5VCopy, hj, ↓reduceIte]
              change lpFin5Coord (c • lpFin5BasisVec 0) 1 = 0
              rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩
        invFun := fun u ↦ lpFin5Coord u.1.1.1 0
        map_add' := fun c₁ c₂ ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact add_smul c₁ c₂ _
        map_smul' := fun r c ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact mul_smul r c _
        left_inv := fun c ↦ by
          change lpFin5Coord (c • lpFin5BasisVec 0) 0 = c
          rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp
        right_inv := fun u ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply lpFin5_ext_coord
          intro k
          have hu1 : lpFin5Coord u.1.1.1 1 = 0 := by
            have := u.2; simp only [lpFin5VCopy, hj, ↓reduceIte] at this; exact this
          have hu2 : lpFin5Coord u.1.1.1 2 = 0 := u.1.2.1
          have hu3 : lpFin5Coord u.1.1.1 3 = 0 := u.1.2.2
          have hu4 : lpFin5Coord u.1.1.1 4 = 0 := u.1.1.2
          change lpFin5Coord ((lpFin5Coord u.1.1.1 0) • lpFin5BasisVec 0) k = lpFin5Coord u.1.1.1 k
          rw [lpFin5Coord_smul, lpFin5Coord_basisVec]
          fin_cases k <;> simp [hu1, hu2, hu3, hu4]
        norm_map' := fun c ↦ by
          change ‖c • lpFin5BasisVec 0‖ = ‖c‖
          have h1 : ‖lpFin5BasisVec 0‖ = 1 := by
            simpa [lpFin5Basis] using lpFin5Basis.orthonormal.1 0
          rw [norm_smul, h1, mul_one] }
    else
      { toFun := fun c ↦
          ⟨⟨⟨c • lpFin5BasisVec 1, by
              change lpFin5Coord (c • lpFin5BasisVec 1) 4 = 0
              rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩,
            ⟨by change lpFin5Coord (c • lpFin5BasisVec 1) 2 = 0
                rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp,
             by change lpFin5Coord (c • lpFin5BasisVec 1) 3 = 0
                rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩⟩,
           by simp only [lpFin5VCopy, hj, ↓reduceIte]
              change lpFin5Coord (c • lpFin5BasisVec 1) 0 = 0
              rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩
        invFun := fun u ↦ lpFin5Coord u.1.1.1 1
        map_add' := fun c₁ c₂ ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact add_smul c₁ c₂ _
        map_smul' := fun r c ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact mul_smul r c _
        left_inv := fun c ↦ by
          change lpFin5Coord (c • lpFin5BasisVec 1) 1 = c
          rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp
        right_inv := fun u ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply lpFin5_ext_coord
          intro k
          have hu0 : lpFin5Coord u.1.1.1 0 = 0 := by
            have := u.2; simp only [lpFin5VCopy, hj, ↓reduceIte] at this; exact this
          have hu2 : lpFin5Coord u.1.1.1 2 = 0 := u.1.2.1
          have hu3 : lpFin5Coord u.1.1.1 3 = 0 := u.1.2.2
          have hu4 : lpFin5Coord u.1.1.1 4 = 0 := u.1.1.2
          change lpFin5Coord ((lpFin5Coord u.1.1.1 1) • lpFin5BasisVec 1) k = lpFin5Coord u.1.1.1 k
          rw [lpFin5Coord_smul, lpFin5Coord_basisVec]
          fin_cases k <;> simp [hu0, hu2, hu3, hu4]
        norm_map' := fun c ↦ by
          change ‖c • lpFin5BasisVec 1‖ = ‖c‖
          have h1 : ‖lpFin5BasisVec 1‖ = 1 := by
            simpa [lpFin5Basis] using lpFin5Basis.orthonormal.1 1
          rw [norm_smul, h1, mul_one] }
  | 1, j => Fin.elim0 j
  | 2, j => Fin.elim0 j

private lemma lpFin5UCopy_zero_val (c : ℂ) :
    ((lpFin5UCopy 0 ⟨0, by decide⟩ c : lpFin5VCopy 0 ⟨0, by decide⟩).1.1.1 :
      Lp ℂ 2 (Measure.count : Measure (Fin 5))) = c • lpFin5BasisVec 0 :=
  rfl

private lemma lpFin5UCopy_one_val (c : ℂ) :
    ((lpFin5UCopy 0 ⟨1, by decide⟩ c : lpFin5VCopy 0 ⟨1, by decide⟩).1.1.1 :
      Lp ℂ 2 (Measure.count : Measure (Fin 5))) = c • lpFin5BasisVec 1 :=
  rfl

private lemma lpFin5V_ortho :
    OrthogonalFamily ℂ (fun i : Fin 3 ↦ lpFin5V i) (fun i ↦ (lpFin5V i).subtypeₗᵢ) := by
  intro i j hij u v
  change ⟪(u.1.1 : Lp ℂ 2 (Measure.count : Measure (Fin 5))),
    (v.1.1 : Lp ℂ 2 (Measure.count : Measure (Fin 5)))⟫_ℂ = 0
  rw [lpFin5_inner_coord, Fin.sum_univ_five]
  have hu4 : lpFin5Coord u.1.1 4 = 0 := u.1.2
  have hv4 : lpFin5Coord v.1.1 4 = 0 := v.1.2
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · rcases u.2 with ⟨hu2, hu3⟩; rcases v.2 with ⟨hv0, hv1, hv3⟩
    simp [hu2, hu3, hu4, hv0, hv1, hv3, hv4]
  · rcases u.2 with ⟨hu2, hu3⟩; rcases v.2 with ⟨hv0, hv1, hv2⟩
    simp [hu2, hu3, hu4, hv0, hv1, hv2, hv4]
  · rcases u.2 with ⟨hu0, hu1, hu3⟩; rcases v.2 with ⟨hv2, hv3⟩
    simp [hu0, hu1, hu3, hu4, hv2, hv3, hv4]
  · exact False.elim (hij rfl)
  · rcases u.2 with ⟨hu0, hu1, hu3⟩; rcases v.2 with ⟨hv0, hv1, hv2⟩
    simp [hu0, hu1, hu3, hu4, hv0, hv1, hv2, hv4]
  · rcases u.2 with ⟨hu0, hu1, hu2⟩; rcases v.2 with ⟨hv2, hv3⟩
    simp [hu0, hu1, hu2, hu4, hv2, hv3, hv4]
  · rcases u.2 with ⟨hu0, hu1, hu2⟩; rcases v.2 with ⟨hv0, hv1, hv3⟩
    simp [hu0, hu1, hu2, hu4, hv0, hv1, hv3, hv4]
  · exact False.elim (hij rfl)

private lemma lpFin5V_span : (⨆ i : Fin 3, lpFin5V i).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro u _
  apply Submodule.le_topologicalClosure
  let ec : Fin 4 → lpFin5Hcusp := fun k ↦ ⟨lpFin5BasisVec k.castSucc, by
    change lpFin5Coord (lpFin5BasisVec k.castSucc) 4 = 0
    rw [lpFin5Coord_basisVec]; fin_cases k <;> simp⟩
  have he0 : ec 0 ∈ lpFin5V 0 := ⟨by change lpFin5Coord _ 2 = 0; rw [lpFin5Coord_basisVec]; simp,
    by change lpFin5Coord _ 3 = 0; rw [lpFin5Coord_basisVec]; simp⟩
  have he1 : ec 1 ∈ lpFin5V 0 := ⟨by change lpFin5Coord _ 2 = 0; rw [lpFin5Coord_basisVec]; simp,
    by change lpFin5Coord _ 3 = 0; rw [lpFin5Coord_basisVec]; simp⟩
  have he2 : ec 2 ∈ lpFin5V 1 := ⟨by change lpFin5Coord _ 0 = 0; rw [lpFin5Coord_basisVec]; simp,
    by change lpFin5Coord _ 1 = 0; rw [lpFin5Coord_basisVec]; simp,
    by change lpFin5Coord _ 3 = 0; rw [lpFin5Coord_basisVec]; simp⟩
  have he3 : ec 3 ∈ lpFin5V 2 := ⟨by change lpFin5Coord _ 0 = 0; rw [lpFin5Coord_basisVec]; simp,
    by change lpFin5Coord _ 1 = 0; rw [lpFin5Coord_basisVec]; simp,
    by change lpFin5Coord _ 2 = 0; rw [lpFin5Coord_basisVec]; simp⟩
  have hdecomp : u = lpFin5Coord u.1 0 • ec 0 + lpFin5Coord u.1 1 • ec 1 +
      lpFin5Coord u.1 2 • ec 2 + lpFin5Coord u.1 3 • ec 3 := by
    apply Subtype.ext; apply lpFin5_ext_coord
    intro k
    simp only [Submodule.coe_add, Submodule.coe_smul, lpFin5Coord_add, lpFin5Coord_smul,
      ec, lpFin5Coord_basisVec]
    have hu4 : lpFin5Coord u.1 4 = 0 := u.2
    fin_cases k <;> simp [hu4]
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0 : Fin 3) he0))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (0 : Fin 3) he1)))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (1 : Fin 3) he2)))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (2 : Fin 3) he3))

private lemma lpFin5VCopy0_ortho :
    OrthogonalFamily ℂ (fun j : Fin 2 ↦ lpFin5VCopy 0 j)
      (fun j ↦ (lpFin5VCopy 0 j).subtypeₗᵢ) := by
  intro j k hjk u v
  change ⟪(u.1.1.1 : Lp ℂ 2 (Measure.count : Measure (Fin 5))),
    (v.1.1.1 : Lp ℂ 2 (Measure.count : Measure (Fin 5)))⟫_ℂ = 0
  rw [lpFin5_inner_coord, Fin.sum_univ_five]
  have hu2 : lpFin5Coord u.1.1.1 2 = 0 := u.1.2.1
  have hu3 : lpFin5Coord u.1.1.1 3 = 0 := u.1.2.2
  have hu4 : lpFin5Coord u.1.1.1 4 = 0 := u.1.1.2
  have hv2 : lpFin5Coord v.1.1.1 2 = 0 := v.1.2.1
  have hv3 : lpFin5Coord v.1.1.1 3 = 0 := v.1.2.2
  have hv4 : lpFin5Coord v.1.1.1 4 = 0 := v.1.1.2
  fin_cases j <;> fin_cases k
  · exact False.elim (hjk rfl)
  · have hu1 : lpFin5Coord u.1.1.1 1 = 0 := u.2
    have hv0 : lpFin5Coord v.1.1.1 0 = 0 := v.2
    simp [hu1, hu2, hu3, hu4, hv0, hv2, hv3, hv4]
  · have hu0 : lpFin5Coord u.1.1.1 0 = 0 := u.2
    have hv1 : lpFin5Coord v.1.1.1 1 = 0 := v.2
    simp [hu0, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  · exact False.elim (hjk rfl)

private lemma lpFin5VCopy0_span :
    (⨆ j : Fin 2, lpFin5VCopy 0 j).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro w _
  apply Submodule.le_topologicalClosure
  let f0 : lpFin5V 0 :=
    ⟨⟨lpFin5BasisVec 0, by change lpFin5Coord _ 4 = 0; rw [lpFin5Coord_basisVec]; simp⟩,
     ⟨by change lpFin5Coord _ 2 = 0; rw [lpFin5Coord_basisVec]; simp,
      by change lpFin5Coord _ 3 = 0; rw [lpFin5Coord_basisVec]; simp⟩⟩
  let f1 : lpFin5V 0 :=
    ⟨⟨lpFin5BasisVec 1, by change lpFin5Coord _ 4 = 0; rw [lpFin5Coord_basisVec]; simp⟩,
     ⟨by change lpFin5Coord _ 2 = 0; rw [lpFin5Coord_basisVec]; simp,
      by change lpFin5Coord _ 3 = 0; rw [lpFin5Coord_basisVec]; simp⟩⟩
  have hf0 : f0 ∈ lpFin5VCopy 0 ⟨0, by decide⟩ := by
    change lpFin5Coord (lpFin5BasisVec 0) 1 = 0; rw [lpFin5Coord_basisVec]; simp
  have hf1 : f1 ∈ lpFin5VCopy 0 ⟨1, by decide⟩ := by
    change lpFin5Coord (lpFin5BasisVec 1) 0 = 0; rw [lpFin5Coord_basisVec]; simp
  have hdecomp : w = lpFin5Coord w.1.1 0 • f0 + lpFin5Coord w.1.1 1 • f1 := by
    apply Subtype.ext; apply Subtype.ext; apply lpFin5_ext_coord
    intro k
    simp only [Submodule.coe_add, Submodule.coe_smul, lpFin5Coord_add, lpFin5Coord_smul]
    have hf0v : f0.1.1 = lpFin5BasisVec 0 := rfl
    have hf1v : f1.1.1 = lpFin5BasisVec 1 := rfl
    rw [hf0v, hf1v, lpFin5Coord_basisVec, lpFin5Coord_basisVec]
    have hw2 : lpFin5Coord w.1.1 2 = 0 := w.2.1
    have hw3 : lpFin5Coord w.1.1 3 = 0 := w.2.2
    have hw4 : lpFin5Coord w.1.1 4 = 0 := w.1.2
    fin_cases k <;> simp [hw2, hw3, hw4]
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ⟨0, by decide⟩ hf0))
    (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ⟨1, by decide⟩ hf1))

private noncomputable def lpFin5Iθ :
    Lp ℂ 2 (Measure.count : Measure (Fin 5)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin 5)) :=
  lpFin5MkOp
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, x.ofLp 3, x.ofLp 2, x.ofLp 4]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }

private lemma lpFin5Coord_Iθ (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) :
    lpFin5Coord (lpFin5Iθ f) 0 = lpFin5Coord f 0 ∧
    lpFin5Coord (lpFin5Iθ f) 1 = lpFin5Coord f 1 ∧
    lpFin5Coord (lpFin5Iθ f) 2 = lpFin5Coord f 3 ∧
    lpFin5Coord (lpFin5Iθ f) 3 = lpFin5Coord f 2 ∧
    lpFin5Coord (lpFin5Iθ f) 4 = lpFin5Coord f 4 :=
  ⟨by rw [lpFin5Iθ, lpFin5Coord_mkOp]; rfl, by rw [lpFin5Iθ, lpFin5Coord_mkOp]; rfl,
   by rw [lpFin5Iθ, lpFin5Coord_mkOp]; rfl, by rw [lpFin5Iθ, lpFin5Coord_mkOp]; rfl,
   by rw [lpFin5Iθ, lpFin5Coord_mkOp]; rfl⟩

private def lpFin5Sigma : Fin 3 ≃ Fin 3 where
  toFun | 0 => 0 | 1 => 2 | 2 => 1
  invFun | 0 => 0 | 1 => 2 | 2 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def lpFin5R (lam₀ : ℂ) :
    Lp ℂ 2 (Measure.count : Measure (Fin 5)) →L[ℂ] Lp ℂ 2 (Measure.count : Measure (Fin 5)) :=
  lpFin5MkOp
    { toFun := fun x ↦ WithLp.toLp 2 ![lam₀ * x.ofLp 0, lam₀ * x.ofLp 1,
        3 * x.ofLp 2, 5 * x.ofLp 3, 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · exact mul_add lam₀ (x.ofLp 0) (y.ofLp 0)
        · exact mul_add lam₀ (x.ofLp 1) (y.ofLp 1)
        · exact mul_add 3 (x.ofLp 2) (y.ofLp 2)
        · exact mul_add 5 (x.ofLp 3) (y.ofLp 3)
        · exact (add_zero (0 : ℂ)).symm
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · exact mul_left_comm lam₀ c (x.ofLp 0)
        · exact mul_left_comm lam₀ c (x.ofLp 1)
        · exact mul_left_comm (3 : ℂ) c (x.ofLp 2)
        · exact mul_left_comm (5 : ℂ) c (x.ofLp 3)
        · exact (mul_zero c).symm }

private lemma lpFin5Coord_R (lam₀ : ℂ) (f : Lp ℂ 2 (Measure.count : Measure (Fin 5))) :
    lpFin5Coord (lpFin5R lam₀ f) 0 = lam₀ * lpFin5Coord f 0 ∧
    lpFin5Coord (lpFin5R lam₀ f) 1 = lam₀ * lpFin5Coord f 1 ∧
    lpFin5Coord (lpFin5R lam₀ f) 2 = 3 * lpFin5Coord f 2 ∧
    lpFin5Coord (lpFin5R lam₀ f) 3 = 5 * lpFin5Coord f 3 ∧
    lpFin5Coord (lpFin5R lam₀ f) 4 = 0 :=
  ⟨by rw [lpFin5R, lpFin5Coord_mkOp]; rfl, by rw [lpFin5R, lpFin5Coord_mkOp]; rfl,
   by rw [lpFin5R, lpFin5Coord_mkOp]; rfl, by rw [lpFin5R, lpFin5Coord_mkOp]; rfl,
   by rw [lpFin5R, lpFin5Coord_mkOp]; rfl⟩

private lemma lpFin5_witness_for_hecke (χ₀ : ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ)
    (T : Finset ℕ) (h : ℕ → Polynomial ℂ) :
    ∃ (R S₁ S₂ : Lp ℂ 2 (Measure.count : Measure (Fin 5)) →L[ℂ]
        Lp ℂ 2 (Measure.count : Measure (Fin 5)))
      (K₁ K₂ : Fin 5 → Fin 5 → ℂ),
      HasL2Kernel S₁ K₁ ∧ HasL2Kernel S₂ K₂ ∧
      R.comp lpFin5Iθ = ContinuousLinearMap.adjoint S₁ ∘L S₂ ∧
      (∀ v ∈ lpFin5Hcuspᗮ, (R.comp lpFin5Iθ) v = 0) ∧
      ∫ x, (∫ z, starRingEnd ℂ (K₁ z x) * K₂ z x ∂Measure.count) ∂Measure.count =
        hilbertOperatorTrace (R.comp lpFin5Iθ) ∧
      hilbertOperatorTrace R = (2 : ℂ) * 7 * heckeProdEval T χ₀ h + 8 ∧
      hilbertOperatorTrace (R.comp lpFin5Iθ) = (2 : ℂ) * 7 * heckeProdEval T χ₀ h := by
  let H := Lp ℂ 2 (Measure.count : Measure (Fin 5))
  have : FiniteDimensional ℂ H := lpFin5_finiteDimensional
  have : CompleteSpace lpFin5Hcusp := FiniteDimensional.completeSpace ℂ lpFin5Hcusp
  have : ∀ i : Fin 3, CompleteSpace (lpFin5V i) :=
    fun i ↦ FiniteDimensional.completeSpace ℂ (lpFin5V i)
  have : ∀ (π : Fin 3) (j : Fin (if π = 0 then 2 else 0)), CompleteSpace (lpFin5VCopy π j) :=
    fun π j ↦ FiniteDimensional.completeSpace ℂ (lpFin5VCopy π j)
  let lam₀ : ℂ := 7 * heckeProdEval T χ₀ h
  let R : H →L[ℂ] H := lpFin5R lam₀
  have hI_cusp : ∀ v ∈ lpFin5Hcusp, lpFin5Iθ v ∈ lpFin5Hcusp := fun v hv ↦ by
    change lpFin5Coord (lpFin5Iθ v) 4 = 0
    rw [(lpFin5Coord_Iθ v).2.2.2.2]
    exact hv
  have hI_block : ∀ π : Fin 3, ∀ v ∈ lpFin5V π,
      (lpFin5Iθ.restrict hI_cusp) v ∈ lpFin5V (lpFin5Sigma π) := by
    intro π v hv
    have hc := lpFin5Coord_Iθ v.1
    fin_cases π
    · exact ⟨by change lpFin5Coord (lpFin5Iθ v.1) 2 = 0; rw [hc.2.2.1]; exact hv.2,
             by change lpFin5Coord (lpFin5Iθ v.1) 3 = 0; rw [hc.2.2.2.1]; exact hv.1⟩
    · exact ⟨by change lpFin5Coord (lpFin5Iθ v.1) 0 = 0; rw [hc.1]; exact hv.1,
             by change lpFin5Coord (lpFin5Iθ v.1) 1 = 0; rw [hc.2.1]; exact hv.2.1,
             by change lpFin5Coord (lpFin5Iθ v.1) 2 = 0; rw [hc.2.2.1]; exact hv.2.2⟩
    · exact ⟨by change lpFin5Coord (lpFin5Iθ v.1) 0 = 0; rw [hc.1]; exact hv.1,
             by change lpFin5Coord (lpFin5Iθ v.1) 1 = 0; rw [hc.2.1]; exact hv.2.1,
             by change lpFin5Coord (lpFin5Iθ v.1) 3 = 0; rw [hc.2.2.2.1]; exact hv.2.2⟩
  have hR_cusp : ∀ v ∈ lpFin5Hcusp, R v ∈ lpFin5Hcusp := fun v _ ↦ (lpFin5Coord_R lam₀ v).2.2.2.2
  have hR_block : ∀ π : Fin 3, ∀ v ∈ lpFin5V π, (R.restrict hR_cusp) v ∈ lpFin5V π := by
    intro π v hv
    have hc := lpFin5Coord_R lam₀ v.1
    fin_cases π
    · exact ⟨by change lpFin5Coord (R v.1) 2 = 0; rw [hc.2.2.1, hv.1, mul_zero],
             by change lpFin5Coord (R v.1) 3 = 0; rw [hc.2.2.2.1, hv.2, mul_zero]⟩
    · exact ⟨by change lpFin5Coord (R v.1) 0 = 0; rw [hc.1, hv.1, mul_zero],
             by change lpFin5Coord (R v.1) 1 = 0; rw [hc.2.1, hv.2.1, mul_zero],
             by change lpFin5Coord (R v.1) 3 = 0; rw [hc.2.2.2.1, hv.2.2, mul_zero]⟩
    · exact ⟨by change lpFin5Coord (R v.1) 0 = 0; rw [hc.1, hv.1, mul_zero],
             by change lpFin5Coord (R v.1) 1 = 0; rw [hc.2.1, hv.2.1, mul_zero],
             by change lpFin5Coord (R v.1) 2 = 0; rw [hc.2.2.1, hv.2.2, mul_zero]⟩
  have hEis : ∀ v ∈ lpFin5Hcuspᗮ, (R.comp lpFin5Iθ) v = 0 := by
    intro v hv
    have hcoord : ∀ k : Fin 4, lpFin5Coord v k.castSucc = 0 := fun k ↦ by
      have hek : lpFin5BasisVec k.castSucc ∈ lpFin5Hcusp := by
        change lpFin5Coord (lpFin5BasisVec k.castSucc) 4 = 0
        rw [lpFin5Coord_basisVec]; fin_cases k <;> simp
      have horth := (Submodule.mem_orthogonal lpFin5Hcusp v).1 hv (lpFin5BasisVec k.castSucc) hek
      rw [lpFin5Coord_eq_coeFn, ← lpFin5_inner_basisVec]
      exact horth
    apply lpFin5_ext_coord
    intro k
    have hrc := lpFin5Coord_R lam₀ (lpFin5Iθ v)
    have hic := lpFin5Coord_Iθ v
    have hc0 : lpFin5Coord v 0 = 0 := hcoord 0
    have hc1 : lpFin5Coord v 1 = 0 := hcoord 1
    have hc2 : lpFin5Coord v 2 = 0 := hcoord 2
    have hc3 : lpFin5Coord v 3 = 0 := hcoord 3
    rw [lpFin5Coord_zero]
    fin_cases k
    · change lpFin5Coord (R (lpFin5Iθ v)) 0 = 0; rw [hrc.1, hic.1, hc0, mul_zero]
    · change lpFin5Coord (R (lpFin5Iθ v)) 1 = 0; rw [hrc.2.1, hic.2.1, hc1, mul_zero]
    · change lpFin5Coord (R (lpFin5Iθ v)) 2 = 0; rw [hrc.2.2.1, hic.2.2.1, hc3, mul_zero]
    · change lpFin5Coord (R (lpFin5Iθ v)) 3 = 0; rw [hrc.2.2.2.1, hic.2.2.2.1, hc2, mul_zero]
    · exact hrc.2.2.2.2
  let S₁ : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
  let S₂ : H →L[ℂ] H := R.comp lpFin5Iθ
  let K₁ : Fin 5 → Fin 5 → ℂ := fun z x ↦ if z = x then 1 else 0
  let K₂ : Fin 5 → Fin 5 → ℂ := fun z x ↦
    match z, x with
    | 0, 0 => lam₀
    | 1, 1 => lam₀
    | 2, 3 => 3
    | 3, 2 => 5
    | _, _ => 0
  have hK₁ : HasL2Kernel S₁ K₁ := lpFin5_hasL2Kernel_of_matrix S₁ K₁ fun f z ↦ by
    simp [S₁, K₁]
    rfl
  have hK₂ : HasL2Kernel S₂ K₂ := lpFin5_hasL2Kernel_of_matrix S₂ K₂ fun f z ↦ by
    have hrc := lpFin5Coord_R lam₀ (lpFin5Iθ f)
    have hic := lpFin5Coord_Iθ f
    rw [Fin.sum_univ_five]
    change lpFin5Coord (lpFin5R lam₀ (lpFin5Iθ f)) z = _
    fin_cases z
    · simp [K₂, hrc.1, hic.1]
    · simp [K₂, hrc.2.1, hic.2.1]
    · simp [K₂, hrc.2.2.1, hic.2.2.1]
    · simp [K₂, hrc.2.2.2.1, hic.2.2.2.1]
    · simp [K₂, hrc.2.2.2.2]
  have hfac : R.comp lpFin5Iθ = ContinuousLinearMap.adjoint S₁ ∘L S₂ := by
    have hadj : ContinuousLinearMap.adjoint S₁ = ContinuousLinearMap.id ℂ H :=
      ContinuousLinearMap.adjoint_id
    rw [hadj]
    exact (ContinuousLinearMap.id_comp S₂).symm
  have hkern := simpleTwistedSpectralTrace_kernel_eq_cuspidal_tsum hK₁ hK₂ lpFin5Hcusp hfac
    hR_cusp hI_cusp hEis lpFin5V_ortho lpFin5V_span lpFin5Sigma hR_block hI_block
  let m : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else 0
  have hCopyOrtho : ∀ π : Fin 3, lpFin5Sigma π = π →
      OrthogonalFamily ℂ (fun j ↦ lpFin5VCopy π j) (fun j ↦ (lpFin5VCopy π j).subtypeₗᵢ) := by
    intro π hπ
    have hπ0 : π = 0 := match π, hπ with
      | 0, _ => rfl | 1, h => by simp [lpFin5Sigma] at h | 2, h => by simp [lpFin5Sigma] at h
    subst hπ0
    exact lpFin5VCopy0_ortho
  have hCopySpan : ∀ π : Fin 3, lpFin5Sigma π = π →
      (⨆ j, lpFin5VCopy π j).topologicalClosure = ⊤ := by
    intro π hπ
    have hπ0 : π = 0 := match π, hπ with
      | 0, _ => rfl | 1, h => by simp [lpFin5Sigma] at h | 2, h => by simp [lpFin5Sigma] at h
    subst hπ0
    exact lpFin5VCopy0_span
  let A : Fin 3 → (ℂ →L[ℂ] ℂ) := fun _ ↦ lam₀ • ContinuousLinearMap.id ℂ ℂ
  have hA_eq : ∀ π : Fin 3, A π = InnerProductSpace.rankOne ℂ (1 : ℂ) (starRingEnd ℂ lam₀) :=
    fun _ ↦ by
      ext
      simp [A, RCLike.inner_apply, mul_comm]
  have hA_tc : ∀ π : Fin 3, lpFin5Sigma π = π →
      A π ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℂ ℂ).finiteSubmodule := by
    intro π _
    rw [hA_eq π]
    exact rankOne_mem_traceClass (1 : ℂ) (starRingEnd ℂ lam₀)
  have hdiag : ∀ π : Fin 3, lpFin5Sigma π = π → ∀ (j : Fin (m π)) (w : ℂ),
      compressSubmodule (lpFin5V π) ((R.restrict hR_cusp).comp (lpFin5Iθ.restrict hI_cusp))
          ((lpFin5UCopy π j w : lpFin5VCopy π j) : lpFin5V π) =
        ((lpFin5UCopy π j (A π w) : lpFin5VCopy π j) : lpFin5V π) := by
    intro π hπ j w
    have hπ0 : π = 0 := match π, hπ with
      | 0, _ => rfl | 1, h => by simp [lpFin5Sigma] at h | 2, h => by simp [lpFin5Sigma] at h
    subst hπ0
    have hinv0 : ∀ v ∈ lpFin5V 0,
        ((R.restrict hR_cusp).comp (lpFin5Iθ.restrict hI_cusp)) v ∈ lpFin5V 0 :=
      fun v hv ↦ hR_block 0 _ (hI_block 0 v hv)
    rw [compressSubmodule_eq_restrict (lpFin5V 0) hinv0]
    apply Subtype.ext; apply Subtype.ext; apply lpFin5_ext_coord
    intro k
    have hAw : A 0 w = lam₀ * w := by simp [A]
    rw [hAw]
    fin_cases j
    · have hrc := lpFin5Coord_R lam₀ (lpFin5Iθ (lpFin5BasisVec 0))
      have hic := lpFin5Coord_Iθ (lpFin5BasisVec 0)
      simp only [ContinuousLinearMap.coe_restrict_apply, ContinuousLinearMap.comp_apply]
      change lpFin5Coord (lpFin5R lam₀ (lpFin5Iθ ((lpFin5UCopy 0 ⟨0, by decide⟩ w).1.1.1))) k =
        lpFin5Coord ((lpFin5UCopy 0 ⟨0, by decide⟩ (lam₀ * w)).1.1.1) k
      rw [lpFin5UCopy_zero_val, lpFin5UCopy_zero_val, map_smul, map_smul, lpFin5Coord_smul,
        lpFin5Coord_smul, lpFin5Coord_basisVec]
      fin_cases k <;> simp [hrc, hic, lpFin5Coord_basisVec, mul_comm]
    · have hrc := lpFin5Coord_R lam₀ (lpFin5Iθ (lpFin5BasisVec 1))
      have hic := lpFin5Coord_Iθ (lpFin5BasisVec 1)
      simp only [ContinuousLinearMap.coe_restrict_apply, ContinuousLinearMap.comp_apply]
      change lpFin5Coord (lpFin5R lam₀ (lpFin5Iθ ((lpFin5UCopy 0 ⟨1, by decide⟩ w).1.1.1))) k =
        lpFin5Coord ((lpFin5UCopy 0 ⟨1, by decide⟩ (lam₀ * w)).1.1.1) k
      rw [lpFin5UCopy_one_val, lpFin5UCopy_one_val, map_smul, map_smul, lpFin5Coord_smul,
        lpFin5Coord_smul, lpFin5Coord_basisVec]
      fin_cases k <;> simp [hrc, hic, lpFin5Coord_basisVec, mul_comm]
  have hA_tr : hilbertOperatorTrace (A 0) = lam₀ := by
    rw [hA_eq 0, hilbertOperatorTrace_rankOne]
    simp [RCLike.inner_apply]
  let W₀ : GL (Fin 2) ℂ → ℂ := fun _ ↦ 1
  have hW₀_one : W₀ 1 = 1 := rfl
  let θ₂ : MulAut (GL (Fin 2) ℂ) := glPinnedTheta 2 (starRingAut (R := ℂ))
  have hfact_tr := simpleTwistedSpectralTrace_factorized_whittaker
    (G := fun _ : ℕ ↦ GL (Fin 2) ℂ) (H_sph := fun _ _ ↦ ℂ)
    lpFin5Hcusp hkern.1 hR_cusp hI_cusp hEis lpFin5V_ortho lpFin5V_span lpFin5Sigma
    hR_block hI_block m lpFin5VCopy hCopyOrtho hCopySpan lpFin5UCopy A hA_tc hdiag
    ({0} : Finset ℕ) T ({0} : Finset ℕ) ({0} : Finset ℕ)
    (fun _ ↦ θ₂)
    (fun _ _ ↦ W₀) (fun _ g ↦ W₀ (g 0)) (fun _ g ↦ W₀ (θ₂ (g 0))) (fun _ ↦ (1 : ℂ))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ rfl)
    (fun _ _ g ↦ by
      simp only [Finset.prod_singleton, one_mul]
      exact (whittakerThetaIntertwiner_apply θ₂ W₀ (g 0)).symm)
    (fun _ _ ↦ ⟨fun _ ↦ 1, by simp [map_one, hW₀_one]⟩)
    (fun _ _ ↦ (1 : ℂ)) (fun _ _ ↦ ContinuousLinearMap.id ℂ ℂ)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ rfl)
    (fun _ _ ↦ (7 : ℂ)) (fun _ ↦ χ₀) h
    (fun π hπ ↦ by
      have hπ0 : π = 0 := match π, hπ with
        | 0, _ => rfl | 1, h => by simp [lpFin5Sigma] at h | 2, h => by simp [lpFin5Sigma] at h
      subst hπ0
      have hsph : hilbertOperatorTrace ((InnerProductSpace.rankOne ℂ (1 : ℂ) (1 : ℂ)).comp
          (ContinuousLinearMap.id ℂ ℂ)) = 1 :=
        operatorTrace_sphericalProj_comp_eq_one (by simp) rfl
      rw [Finset.prod_singleton, Finset.prod_singleton, hsph, hA_tr]
      simp [lam₀])
  have htr_val : hilbertOperatorTrace (R.comp lpFin5Iθ) = (2 : ℂ) * 7 * heckeProdEval T χ₀ h := by
    rw [hfact_tr]
    have hfilt : (Finset.univ.filter (fun π : Fin 3 ↦ lpFin5Sigma π = π)) =
        ({0} : Finset (Fin 3)) := by decide
    rw [hfilt, Finset.sum_singleton]
    simp [m]
  have hR_tc : R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.id_comp R ▸ (isHilbertSchmidtOp_of_finiteDimensional _).comp_mem_traceClass
      (isHilbertSchmidtOp_of_finiteDimensional _)
  have hR_tr : hilbertOperatorTrace R = (2 : ℂ) * 7 * heckeProdEval T χ₀ h + 8 := by
    rw [← tsum_inner_apply_eq_hilbertOperatorTrace_of_mem_traceClass hR_tc
      lpFin5Basis.toHilbertBasis, tsum_fintype, Fin.sum_univ_five]
    have hdiagR : ∀ i : Fin 5,
        ⟪lpFin5Basis.toHilbertBasis i, R (lpFin5Basis.toHilbertBasis i)⟫_ℂ =
          lpFin5Coord (R (lpFin5BasisVec i)) i := fun i ↦ by
      have hb : lpFin5Basis.toHilbertBasis i = lpFin5BasisVec i := by simp [lpFin5Basis]
      rw [hb, lpFin5_inner_basisVec, lpFin5Coord_eq_coeFn]
    simp_rw [hdiagR]
    have h0 := (lpFin5Coord_R lam₀ (lpFin5BasisVec 0)).1
    have h1 := (lpFin5Coord_R lam₀ (lpFin5BasisVec 1)).2.1
    have h2 := (lpFin5Coord_R lam₀ (lpFin5BasisVec 2)).2.2.1
    have h3 := (lpFin5Coord_R lam₀ (lpFin5BasisVec 3)).2.2.2.1
    have h4 := (lpFin5Coord_R lam₀ (lpFin5BasisVec 4)).2.2.2.2
    simp only [lpFin5Coord_basisVec, ↓reduceIte, mul_one] at h0 h1 h2 h3
    change lpFin5Coord (lpFin5R lam₀ (lpFin5BasisVec 0)) 0 +
      lpFin5Coord (lpFin5R lam₀ (lpFin5BasisVec 1)) 1 +
      lpFin5Coord (lpFin5R lam₀ (lpFin5BasisVec 2)) 2 +
      lpFin5Coord (lpFin5R lam₀ (lpFin5BasisVec 3)) 3 +
      lpFin5Coord (lpFin5R lam₀ (lpFin5BasisVec 4)) 4 = _
    rw [h0, h1, h2, h3, h4]
    dsimp only [lam₀]
    ring
  exact ⟨R, S₁, S₂, K₁, K₂, hK₁, hK₂, hfac, hEis, hkern.2.1, hR_tr, htr_val⟩

/-- **Integrated twisted spectral trace and packet isolation witness on
$L^2(\mathrm{Fin}\,5, \mu_{\mathrm{count}})$**:
Directly instantiates `simpleTwistedSpectralTrace_kernel_eq_cuspidal_tsum`,
`simpleTwistedSpectralTrace_factorized_whittaker`, and
`twistedSpectralTrace_packet_isolation_distinct` on $H = L^2(\mathrm{Fin}\,5, \mu_{\mathrm{count}})
= H_{\mathrm{cusp}} \oplus H_{\mathrm{Eis}}$, where:
- $H_{\mathrm{cusp}} = V_0 \oplus V_1 \oplus V_2$ ($\dim H_{\mathrm{cusp}} = 4$,
  $H_{\mathrm{cusp}}^\perp \neq 0$, $I_\theta \neq \mathrm{id}$) with $\theta$-stable
  multiplicity-$2$ block $V_0 = \mathrm{span}\{e_0, e_1\}$ (splitting into $2$ isometric copies
  of $\mathbb{C}$), non-$\theta$-stable swapped pair $V_1 = \mathrm{span}\{e_2\} \leftrightarrow
  V_2 = \mathrm{span}\{e_3\}$, and $1$-dimensional Eisenstein complement $H_{\mathrm{Eis}} =
  \mathrm{span}\{e_4\}$;
- $R(\phi)$ annihilates $H_{\mathrm{Eis}}$, acts on $V_0$ by $7 \prod_{v \in T} \chi_0(h_v)$
  (ramified trace $7$, global Whittaker scalar $c_\pi = 1$, unramified spherical trace $1$), and
  acts on $V_1, V_2$ by eigenvalues $3, 5$ (so $\mathrm{Tr}_H(R) = \mathrm{Tr}_H(R \circ I_\theta)
  + 8$);
- $R \circ I_\theta = S_1^\dagger \circ S_2$ has explicit $L^2$-kernels $(K_1, K_2)$ whose diagonal
  integral equals $\mathrm{Tr}_H(R \circ I_\theta) = 2 \cdot 7 \cdot \prod_{v \in T} \chi_0(h_v)$,
  and unramified Hecke packet isolation uniquely recovers the weight
  $14 = m(\pi_0) \cdot t_S(\pi_0)$ against any competing Satake family $\chi_1 \neq \chi_0$. -/
private theorem exists_integrated_twisted_packet_isolation_witness :
    let H := Lp ℂ 2 (Measure.count : Measure (Fin 5))
    ∃ (Hcusp : Submodule ℂ H) (_ : CompleteSpace Hcusp)
      (Iθ : H →L[ℂ] H)
      (χ₀ χ₁ : ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ),
      Module.finrank ℂ Hcusp = 4 ∧ Hcuspᗮ ≠ ⊥ ∧ Iθ ≠ ContinuousLinearMap.id ℂ H ∧
      (∀ v ∉ ({0} : Finset ℕ), χ₀ v ≠ χ₁ v) ∧
      (∀ (T : Finset ℕ) (h : ℕ → Polynomial ℂ),
        ∃ (R S₁ S₂ : H →L[ℂ] H) (K₁ K₂ : Fin 5 → Fin 5 → ℂ),
          HasL2Kernel S₁ K₁ ∧ HasL2Kernel S₂ K₂ ∧
          R.comp Iθ = ContinuousLinearMap.adjoint S₁ ∘L S₂ ∧
          (∀ v ∈ Hcuspᗮ, (R.comp Iθ) v = 0) ∧
          ∫ x, (∫ z, starRingEnd ℂ (K₁ z x) * K₂ z x ∂Measure.count) ∂Measure.count =
            hilbertOperatorTrace (R.comp Iθ) ∧
          hilbertOperatorTrace R = (2 : ℂ) * 7 * heckeProdEval T χ₀ h + 8 ∧
          hilbertOperatorTrace (R.comp Iθ) = (2 : ℂ) * 7 * heckeProdEval T χ₀ h) ∧
      (∀ (m₀ m₁ : ℂ),
        (∀ (T : Finset ℕ), Disjoint T ({0} : Finset ℕ) → ∀ (h : ℕ → Polynomial ℂ),
          m₀ * heckeProdEval T χ₀ h + m₁ * heckeProdEval T χ₁ h =
            ((2 : ℂ) * 7) * heckeProdEval T χ₀ h + (0 : ℂ) * heckeProdEval T χ₁ h) →
        m₀ = 14 ∧ m₁ = 0) := by
  dsimp only
  have : FiniteDimensional ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 5))) :=
    lpFin5_finiteDimensional
  have : CompleteSpace lpFin5Hcusp := FiniteDimensional.completeSpace ℂ lpFin5Hcusp
  have hdim_cusp : Module.finrank ℂ lpFin5Hcusp = 4 := by
    let proj4 : Lp ℂ 2 (Measure.count : Measure (Fin 5)) →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ lpFin5Coord f 4
        map_add' := fun f g ↦ lpFin5Coord_add f g 4
        map_smul' := fun c f ↦ lpFin5Coord_smul c f 4 }
    have hker : LinearMap.ker proj4 = lpFin5Hcusp := by ext f; rfl
    have hsurj : LinearMap.range proj4 = ⊤ := Submodule.eq_top_iff'.2 fun z ↦
      ⟨z • lpFin5BasisVec 4, by
        change lpFin5Coord (z • lpFin5BasisVec 4) 4 = z
        rw [lpFin5Coord_smul, lpFin5Coord_basisVec]; simp⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker proj4
    have hdimH : Module.finrank ℂ (Lp ℂ 2 (Measure.count : Measure (Fin 5))) = 5 := by
      rw [LinearEquiv.finrank_eq lpFin5Basis.repr.toLinearEquiv, finrank_euclideanSpace_fin]
    rw [hsurj, hker, finrank_top, Module.finrank_self, hdimH] at hrn
    omega
  have heis_ne : lpFin5Hcuspᗮ ≠ ⊥ := by
    intro hbot
    have hmem : lpFin5BasisVec 4 ∈ lpFin5Hcuspᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [lpFin5_inner_coord, Fin.sum_univ_five]
      have hu4 : lpFin5Coord u 4 = 0 := hu
      simp [lpFin5Coord_basisVec, hu4]
    rw [hbot, Submodule.mem_bot] at hmem
    have h4 := congrArg (fun f ↦ lpFin5Coord f 4) hmem
    rw [lpFin5Coord_basisVec, lpFin5Coord_zero] at h4
    norm_num at h4
  have hI_ne : lpFin5Iθ ≠ ContinuousLinearMap.id ℂ _ := by
    intro hid
    have h2 := congrArg (fun T ↦ lpFin5Coord (T (lpFin5BasisVec 2)) 3) hid
    change lpFin5Coord (lpFin5Iθ (lpFin5BasisVec 2)) 3 = lpFin5Coord (lpFin5BasisVec 2) 3 at h2
    rw [(lpFin5Coord_Iθ (lpFin5BasisVec 2)).2.2.2.1, lpFin5Coord_basisVec,
      lpFin5Coord_basisVec] at h2
    norm_num at h2
  let χ₀ : ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ := fun _ ↦ Polynomial.aeval (1 : ℂ)
  let χ₁ : ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ := fun _ ↦ Polynomial.aeval (2 : ℂ)
  have hne : ∀ v ∉ ({0} : Finset ℕ), χ₀ v ≠ χ₁ v := by
    intro _ _ heq
    have hX := AlgHom.congr_fun heq Polynomial.X
    simp only [χ₀, χ₁, Polynomial.aeval_X] at hX
    norm_num at hX
  refine ⟨lpFin5Hcusp, inferInstance, lpFin5Iθ, χ₀, χ₁, hdim_cusp, heis_ne, hI_ne, hne,
    fun T h ↦ lpFin5_witness_for_hecke χ₀ T h, ?_⟩
  · intro m₀ m₁ heq
    let χ : Fin 2 → ∀ _v : ℕ, Polynomial ℂ →ₐ[ℂ] ℂ := fun i ↦ if i = 0 then χ₀ else χ₁
    let c₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then m₀ else m₁
    let c₂ : Fin 2 → ℂ := fun i ↦ if i = 0 then (2 : ℂ) * 7 else 0
    have hdist : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ j ∈ (Finset.univ : Finset (Fin 2)),
        (∀ v ∉ ({0} : Finset ℕ), χ i v = χ j v) → i = j := by
      intro i _ j _ hsame
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact hne 1 (by simp) (hsame 1 (by simp))
      · exfalso; exact hne 1 (by simp) (hsame 1 (by simp)).symm
      · rfl
    have heq' : ∀ (T : Finset ℕ), Disjoint T ({0} : Finset ℕ) → ∀ (h : ℕ → Polynomial ℂ),
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), c₁ i * heckeProdEval T (χ i) h =
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), c₂ i * heckeProdEval T (χ i) h := by
      intro T hT h
      simpa [Fin.sum_univ_two, c₁, c₂, χ] using heq T hT h
    have hiso := twistedSpectralTrace_packet_isolation_distinct ({0} : Finset ℕ) Finset.univ
      c₁ c₂ χ hdist heq'
    refine ⟨?_, ?_⟩
    · have h0 := hiso 0 (Finset.mem_univ 0)
      simpa [c₁, c₂] using h0.trans (by norm_num : ((2 : ℂ) * 7) = 14)
    · simpa [c₁, c₂] using hiso 1 (Finset.mem_univ 1)

end Witnesses

end PaperLib.RepresentationTheory.TwistedTrace
