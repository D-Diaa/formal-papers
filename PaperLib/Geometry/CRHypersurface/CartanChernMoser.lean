module

public import PaperLib.Geometry.CRHypersurface.DegenerateLocus
public import PaperLib.Geometry.CRHypersurface.SegreCurvature

import PaperLib.Geometry.Complex.CRHypersurface.ProjectiveTractor
import PaperLib.Geometry.Complex.CRHypersurface.PseudosphericalNecessary

/-!
# Cartan--Tresse--Hachtroudi--Chern--Moser Local Sphericity and Pseudosphericity Criteria

Local biholomorphic equivalence criteria for smooth real-analytic Cauchy--Riemann (CR)
hypersurfaces relative to model Heisenberg spheres and pseudospheres:
1. Isometric properties of the $n = 1$ coordinate identifications `TauCeti.equivFinOneCn1` and
   `TauCeti.equivFinOneGraphArg`, and open-domain Heisenberg base cases
   (`TauCeti.isSphericalAt_graphedHypersurface_heisenbergSphereGraphingFunC2_iff`,
   `TauCeti.isSomePseudoSphericalAt_graphedHypersurfaceTBar_heisenbergGraphingFunTBar_iff`).
2. **Cartan--Tresse--Chern--Moser--Merker local sphericity criterion in $\mathbb{C}^2$**
   (`TauCeti.isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt`): at an analytic,
   intrinsically real, Segre--Levi nondegenerate point $p \in \Gamma_\Theta(U)$ ($U \subseteq
   \mathbb{C}^2$ open), local sphericity of $\Gamma_\Theta(U)$ at $p$ is equivalent to Segre
   sphericity $\mathcal{D}(\Theta)^4(\Theta_{zz}) =^{\mathcal{N}(\kappa_{(1)}(p))} 0$.
3. **Cartan--Hachtroudi--Tanaka--Chern--Moser--Merker local pseudosphericity criterion in
   $\mathbb{C}^{n+1}$ ($n \ge 2$)**
   (`TauCeti.isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_isSegreHachtroudiFlatAt`): for
   $n \ge 2$, at an analytic, intrinsically real, Segre--Levi nondegenerate point
   $p \in \Gamma_{n, \Theta}(U_0)$ ($U_0 \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times
   \mathbb{C}$ open), local pseudosphericity of $\Gamma_{n, \Theta}(U_0)$ at $p$ is equivalent to
   Segre--Hachtroudi flatness $\mathcal{W}_n(\Theta) =^{\mathcal{N}(\kappa_n(p))} 0$.
4. Chart-level consequences for recentered graphing functions, bundled $n = 1$ graphed
   hypersurfaces, and intrinsic complex-affine graphing charts on arbitrary smooth real-analytic CR
   hypersurfaces $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$.

## Main results

- `TauCeti.norm_equivFinOneCn1`, `TauCeti.norm_equivFinOneGraphArg`,
  `TauCeti.isSphericalAt_graphedHypersurface_heisenbergSphereGraphingFunC2_iff`,
  `TauCeti.isSomePseudoSphericalAt_graphedHypersurfaceTBar_heisenbergGraphingFunTBar_iff`.
- `TauCeti.isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt`,
  `TauCeti.isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_isSegreHachtroudiFlatAt`.
- `TauCeti.isSphericalAt_graphedHypersurface_iff_recenter_zero`,
  `TauCeti.isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_recenter_zero`,
  `TauCeti.isSomePseudoSphericalAt_one_graphedHypersurfaceTBar_iff_isSegreSphericalAt`,
  `TauCeti.IsRealAnalyticCRHypersurface.exists_chart_isSphericalAt_iff`,
  `TauCeti.IsRealAnalyticCRHypersurface.isSomePseudoSphericalAt_iff_of_chart`,
  `TauCeti.IsRealAnalyticCRHypersurface.exists_chart_isSomePseudoSphericalAt_iff`.

## References

- A. Tresse, *Détermination des invariants ponctuels de l'équation différentielle ordinaire du
  second ordre $y'' = \omega(x, y, y')$*, Acta Math. 18 (1894/1896), 1--88.
- É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17--90.
- M. Hachtroudi, *Les espaces d'éléments à connexion projective normale*, Hermann, Paris (1937).
- S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974),
  219--271.
-/

@[expose] public section

open Filter Metric PaperLib.Geometry.CRHypersurface
  PaperLib.Geometry.Complex.CRHypersurface Set Topology

namespace TauCeti

open PaperLib

/-! ### Part 1: Standard Lean axioms Isometric Identifications and Open-Domain Heisenberg Base Cases
-/

section StandardLeanAxiomsBaseCases

/-- `equivFinOneCn1` preserves the $L^\infty$ product/pi norm identically. -/
theorem norm_equivFinOneCn1 (p : (Fin 1 → ℂ) × ℂ) :
    ‖equivFinOneCn1 p‖ = ‖p‖ := by
  have h1 : ‖p.1‖ = ‖p.1 0‖ := by
    refine le_antisymm ?_ (norm_le_pi_norm p.1 0)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (p.1 0))).mpr fun j ↦ by
      fin_cases j; exact le_rfl
  simp [equivFinOneCn1_apply, Prod.norm_def, h1]

/-- `equivFinOneCn1.symm` preserves the $L^\infty$ product/pi norm identically. -/
theorem norm_equivFinOneCn1_symm (q : ℂ × ℂ) :
    ‖equivFinOneCn1.symm q‖ = ‖q‖ := by
  simpa using (norm_equivFinOneCn1 (equivFinOneCn1.symm q)).symm

/-- `equivFinOneGraphArg` preserves the $L^\infty$ product/pi norm identically. -/
theorem norm_equivFinOneGraphArg (x : (Fin 1 → ℂ) × (Fin 2 → ℂ)) :
    ‖equivFinOneGraphArg x‖ = ‖x‖ := by
  have h1 : ‖x.1‖ = ‖x.1 0‖ := by
    refine le_antisymm ?_ (norm_le_pi_norm x.1 0)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x.1 0))).mpr fun j ↦ by
      fin_cases j; exact le_rfl
  have h2 : ‖x.2‖ = max ‖x.2 0‖ ‖x.2 1‖ := by
    refine le_antisymm ?_ (max_le (norm_le_pi_norm x.2 0) (norm_le_pi_norm x.2 1))
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg (x.2 0)))).mpr fun μ ↦ ?_
    fin_cases μ
    · exact le_max_left _ _
    · exact le_max_right _ _
  simp [equivFinOneGraphArg_apply, Prod.norm_def, h1, h2]

/-- `equivFinOneGraphArg.symm` preserves the $L^\infty$ product/pi norm identically. -/
theorem norm_equivFinOneGraphArg_symm (y : ℂ × ℂ × ℂ) :
    ‖equivFinOneGraphArg.symm y‖ = ‖y‖ := by
  simpa using (norm_equivFinOneGraphArg (equivFinOneGraphArg.symm y)).symm

/-- Base case (under standard Lean axioms) of the $\mathbb{C}^2$ sphericity criterion on any open
  graphing domain $U$
for the model Heisenberg sphere graphing function `heisenbergSphereGraphingFunC2`. -/
theorem isSphericalAt_graphedHypersurface_heisenbergSphereGraphingFunC2_iff
    {U : Set (ℂ × ℂ)} {p : ℂ × ℂ} (hU : IsOpen U)
    (hp : p ∈ graphedHypersurface heisenbergSphereGraphingFunC2 U) :
    IsSphericalAt (graphedHypersurface heisenbergSphereGraphingFunC2 U) p ↔
      IsSegreSphericalAt heisenbergSphereGraphingFunC2 (conjPtC2 p) := by
  have hset : graphedHypersurface heisenbergSphereGraphingFunC2 U = heisenbergSphereC2 ∩ U := by
    rw [heisenbergSphereC2_eq_graphedHypersurface]
    ext q
    simp [mem_graphedHypersurface_iff, and_comm]
  have hpH : p ∈ heisenbergSphereC2 := by
    rw [heisenbergSphereC2_eq_graphedHypersurface]
    exact ⟨mem_univ p, hp.2⟩
  rw [hset, isSphericalAt_inter_open_iff hU hp.1,
    isSphericalAt_heisenbergSphereC2_iff_isSegreSphericalAt hpH]

/-- Base case (under standard Lean axioms) of the $\mathbb{C}^{n+1}$ pseudosphericity criterion on
  any open graphing
domain $U_0$ for every model Heisenberg $(k, n-k)$-pseudosphere graphing function ($k \le n$). -/
theorem isSomePseudoSphericalAt_graphedHypersurfaceTBar_heisenbergGraphingFunTBar_iff
    {n k : ℕ} (hk : k ≤ n) {U₀ : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ}
    (hU₀ : IsOpen U₀) (hp : p ∈ graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) U₀) :
    IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) U₀) p ↔
      IsSegreHachtroudiFlatAt n (heisenbergGraphingFunTBar n k) (conjTBar n p) := by
  have hset : graphedHypersurfaceTBar n (heisenbergGraphingFunTBar n k) U₀ =
      heisenbergPseudosphere n k ∩ U₀ := by
    rw [heisenbergPseudosphere_eq_graphedHypersurfaceTBar]
    ext q
    simp [mem_graphedHypersurfaceTBar_iff, and_comm]
  have hpH : p ∈ heisenbergPseudosphere n k := by
    rw [heisenbergPseudosphere_eq_graphedHypersurfaceTBar]
    exact ⟨mem_univ p, hp.2⟩
  rw [hset, isSomePseudoSphericalAt_inter_open_iff hU₀ hp.1,
    isSomePseudoSphericalAt_heisenbergPseudosphere_iff_isSegreHachtroudiFlatAt hk hpH]

end StandardLeanAxiomsBaseCases

/-! ### Part 2: Canonical Local Sphericity and Pseudosphericity Criteria -/

section CanonicalCriteria

/-- **Cartan--Tresse--Chern--Moser--Merker local sphericity criterion in $\mathbb{C}^2$**
(Tresse 1896, *Acta Math.* 18, 1--88; É. Cartan 1932, *Ann. Mat. Pura Appl.* (4) 11, 17--90;
Chern--Moser 1974, *Acta Math.* 133, 219--271; Merker 2010, *Acta Univ. Upsaliensis* 86,
217--250): for any open graphing domain $U \subseteq \mathbb{C} \times \mathbb{C}$ and any point
$p \in \Gamma_\Theta(U)$ at which $\Theta : \mathbb{C}^3 \to \mathbb{C}$ is complex-analytic,
satisfies the scalar intrinsic reality condition `IsRealGraphingFunC2At`, and is Segre--Levi
nondegenerate (`IsLeviNondegenerateC2At`), $\Gamma_\Theta(U)$ is locally spherical at $p$ if and
only if $\Theta$ is Segre spherical at $\kappa_{(1)}(p)$. -/
theorem isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt
    {U : Set (ℂ × ℂ)} {Θ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hU : IsOpen U) (hp : p ∈ graphedHypersurface Θ U)
    (hΘ : AnalyticAt ℂ Θ (conjPtC2 p))
    (hreal : IsRealGraphingFunC2At Θ (conjPtC2 p))
    (hlevi : IsLeviNondegenerateC2At Θ (conjPtC2 p)) :
    IsSphericalAt (graphedHypersurface Θ U) p ↔ IsSegreSphericalAt Θ (conjPtC2 p) := by
  obtain ⟨hpU, hp_eq⟩ := mem_graphedHypersurface_iff.mp hp
  let U' : Set (ℂ × ℂ) := {q | q + p ∈ U}
  have hU'o : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
  have h0U' : (0 : ℂ × ℂ) ∈ U' := by simpa [U'] using hpU
  let Θ₀ := recenterGraphingFun Θ (conjPtC2 p)
  have hΘ₀_0 : Θ₀ 0 = 0 := recenterGraphingFun_zero Θ (conjPtC2 p)
  have h0_gr : (0 : ℂ × ℂ) ∈ graphedHypersurface Θ₀ U' := by
    rw [mem_graphedHypersurface_iff]
    exact ⟨h0U', by simpa using (show Θ₀ (0, 0, 0) = 0 from hΘ₀_0).symm⟩
  have hΘ₀_an : AnalyticAt ℂ Θ₀ 0 := analyticAt_recenterGraphingFun (by simpa using hΘ)
  have hreal₀ : IsRealGraphingFunC2At Θ₀ 0 := isRealGraphingFunC2At_recenterGraphingFun hp_eq hreal
  have hlevi₀ : IsLeviNondegenerateC2At Θ₀ 0 :=
    (isLeviNondegenerateC2At_recenterGraphingFun_zero_iff Θ (conjPtC2 p)).mpr hlevi
  have himg : (fun x ↦ x - p) '' graphedHypersurface Θ U = graphedHypersurface Θ₀ U' := by
    ext y
    simp only [mem_image, mem_graphedHypersurface_iff, U', mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hqU, hq_eq⟩, rfl⟩
      exact ⟨by simpa using hqU, (graphed_eq_recenterGraphingFun_iff Θ hp_eq q).mp hq_eq⟩
    · rintro ⟨hyU, hy_eq⟩
      refine ⟨y + p, ⟨hyU, ?_⟩, add_sub_cancel_right y p⟩
      rw [graphed_eq_recenterGraphingFun_iff Θ hp_eq (y + p), add_sub_cancel_right]
      exact hy_eq
  have haff := isSphericalAt_affine_image_iff (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)) p
    (M := graphedHypersurface Θ U) (p := p)
  simp only [ContinuousLinearEquiv.refl_apply, sub_self, himg] at haff
  rw [← haff, ← isSegreSphericalAt_recenterGraphingFun_zero_iff Θ (conjPtC2 p)]
  exact ⟨isSegreSphericalAt_zero_of_isSphericalAt hU'o h0_gr hΘ₀_an hreal₀ hlevi₀,
    isSphericalAt_zero_of_isSegreSphericalAt hU'o h0_gr hΘ₀_an hreal₀ hlevi₀⟩

/-- **Cartan--Hachtroudi--Tanaka--Chern--Moser--Merker local pseudosphericity criterion in
$\mathbb{C}^{n+1}$ ($n \ge 2$)** (É. Cartan 1932; Hachtroudi 1937, *Les espaces d'éléments à
connexion projective normale*, Hermann; Tanaka 1962, *J. Math. Soc. Japan* 14, 397--429;
Chern--Moser 1974, *Acta Math.* 133, 219--271, §§2--4; Merker 2009, *Lie Groups: New Research*,
191--245): for any $n \ge 2$, any open graphing domain
$U_0 \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$, and any point
$p \in \Gamma_{n, \Theta}(U_0)$ at which $\Theta$ is complex-analytic, satisfies the intrinsic
reality condition `IsRealGraphingFunCn1At`, and is Segre--Levi nondegenerate
(`IsLeviNondegenerateCn1At`), $\Gamma_{n, \Theta}(U_0)$ is locally pseudospherical at $p$ (locally
biholomorphic at $p$ to $(\mathbb{H}_{n, l}, 0)$ for some $0 \le 2l \le n$) if and only if
$\Theta$ is Segre--Hachtroudi flat at $\kappa_n(p)$. -/
theorem isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_isSegreHachtroudiFlatAt
    {n : ℕ} (hn : 2 ≤ n) {U₀ : Set ((Fin n → ℂ) × ℂ)}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {p : (Fin n → ℂ) × ℂ}
    (hU₀ : IsOpen U₀) (hp : p ∈ graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ (conjTBar n p))
    (hreal : IsRealGraphingFunCn1At n Θ (conjTBar n p))
    (hlevi : IsLeviNondegenerateCn1At n Θ (conjTBar n p)) :
    IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n Θ U₀) p ↔
      IsSegreHachtroudiFlatAt n Θ (conjTBar n p) := by
  obtain ⟨hpU₀, hp_eq⟩ := mem_graphedHypersurfaceTBar_iff.mp hp
  let U₀' : Set ((Fin n → ℂ) × ℂ) := {q | q + p ∈ U₀}
  have hU₀'o : IsOpen U₀' := hU₀.preimage (continuous_id.add continuous_const)
  have h0U₀' : (0 : (Fin n → ℂ) × ℂ) ∈ U₀' := by simpa [U₀'] using hpU₀
  let Θ₀ := recenterGraphingFun Θ (conjTBar n p)
  have hΘ₀_0 : Θ₀ 0 = 0 := recenterGraphingFun_zero Θ (conjTBar n p)
  have h0_gr : (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n Θ₀ U₀' := by
    rw [mem_graphedHypersurfaceTBar_iff, conjTBar_zero]
    exact ⟨h0U₀', hΘ₀_0.symm⟩
  have hΘ₀_an : AnalyticAt ℂ Θ₀ 0 := analyticAt_recenterGraphingFun (by simpa using hΘ)
  have hreal₀ : IsRealGraphingFunCn1At n Θ₀ 0 :=
    isRealGraphingFunCn1At_recenterGraphingFun_zero hp_eq hreal
  have hlevi₀ : IsLeviNondegenerateCn1At n Θ₀ 0 := by
    dsimp [Θ₀]
    rwa [isLeviNondegenerateCn1At_recenterGraphingFun_zero_iff]
  have himg : (fun x ↦ x - p) '' graphedHypersurfaceTBar n Θ U₀ =
      graphedHypersurfaceTBar n Θ₀ U₀' := by
    ext y
    simp only [mem_image, mem_graphedHypersurfaceTBar_iff, U₀', mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hqU₀, hq_eq⟩, rfl⟩
      exact ⟨by simpa using hqU₀,
        (graphedTBar_eq_recenterGraphingFun_iff n Θ hp_eq q).mp hq_eq⟩
    · rintro ⟨hyU₀, hy_eq⟩
      refine ⟨y + p, ⟨hyU₀, ?_⟩, add_sub_cancel_right y p⟩
      rw [graphedTBar_eq_recenterGraphingFun_iff n Θ hp_eq (y + p), add_sub_cancel_right]
      exact hy_eq
  have haff := isSomePseudoSphericalAt_affine_image_iff
    (ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × ℂ)) p
    (M := graphedHypersurfaceTBar n Θ U₀) (p := p)
  simp only [ContinuousLinearEquiv.refl_apply, sub_self, himg] at haff
  rw [← haff, ← isSegreHachtroudiFlatAt_recenterGraphingFun_zero_iff]
  exact ⟨isSegreHachtroudiFlatAt_zero_of_isSomePseudoSphericalAt hU₀'o h0_gr hΘ₀_an hreal₀ hlevi₀,
    isSomePseudoSphericalAt_zero_of_isSegreHachtroudiFlatAt hn hU₀'o h0_gr hΘ₀_an hreal₀ hlevi₀⟩

end CanonicalCriteria

/-! ### Part 3: Recentered, Bundled `n = 1`, and Intrinsic Chart Corollaries -/

section ChartCorollaries

/-- Recentered form of `isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt` at the origin of
the translated complexified graphing coordinates. -/
theorem isSphericalAt_graphedHypersurface_iff_recenter_zero
    {U : Set (ℂ × ℂ)} {Θ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hU : IsOpen U) (hp : p ∈ graphedHypersurface Θ U)
    (hΘ : AnalyticAt ℂ Θ (conjPtC2 p))
    (hreal : IsRealGraphingFunC2At Θ (conjPtC2 p))
    (hlevi : IsLeviNondegenerateC2At Θ (conjPtC2 p)) :
    IsSphericalAt (graphedHypersurface Θ U) p ↔
      IsSegreSphericalAt (recenterGraphingFun Θ (conjPtC2 p)) 0 := by
  rw [isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt hU hp hΘ hreal hlevi,
    isSegreSphericalAt_recenterGraphingFun_zero_iff]

/-- Recentered form of
`isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_isSegreHachtroudiFlatAt` at the origin of the
translated complexified graphing coordinates ($n \ge 2$). -/
theorem isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_recenter_zero
    {n : ℕ} (hn : 2 ≤ n) {U₀ : Set ((Fin n → ℂ) × ℂ)}
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ} {p : (Fin n → ℂ) × ℂ}
    (hU₀ : IsOpen U₀) (hp : p ∈ graphedHypersurfaceTBar n Θ U₀)
    (hΘ : AnalyticAt ℂ Θ (conjTBar n p))
    (hreal : IsRealGraphingFunCn1At n Θ (conjTBar n p))
    (hlevi : IsLeviNondegenerateCn1At n Θ (conjTBar n p)) :
    IsSomePseudoSphericalAt n (graphedHypersurfaceTBar n Θ U₀) p ↔
      IsSegreHachtroudiFlatAt n (recenterGraphingFun Θ (conjTBar n p)) 0 := by
  rw [isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_isSegreHachtroudiFlatAt hn hU₀ hp hΘ
      hreal hlevi,
    isSegreHachtroudiFlatAt_recenterGraphingFun_zero_iff]

/-- Bundled $n = 1$ local pseudosphericity criterion on $(\mathrm{Fin}\, 1 \to \mathbb{C}) \times
\mathbb{C}$, transporting `isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt` along
`equivFinOneCn1` and `equivFinOneGraphArg`. -/
theorem isSomePseudoSphericalAt_one_graphedHypersurfaceTBar_iff_isSegreSphericalAt
    {U₀ : Set ((Fin 1 → ℂ) × ℂ)} {Θ : (Fin 1 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {p : (Fin 1 → ℂ) × ℂ}
    (hU₀ : IsOpen U₀) (hp : p ∈ graphedHypersurfaceTBar 1 Θ U₀)
    (hΘ : AnalyticAt ℂ Θ (conjTBar 1 p))
    (hreal : IsRealGraphingFunCn1At 1 Θ (conjTBar 1 p))
    (hlevi : IsLeviNondegenerateCn1At 1 Θ (conjTBar 1 p)) :
    IsSomePseudoSphericalAt 1 (graphedHypersurfaceTBar 1 Θ U₀) p ↔
      IsSegreSphericalAt (Θ ∘ equivFinOneGraphArg.symm) (equivFinOneGraphArg (conjTBar 1 p)) := by
  let U : Set (ℂ × ℂ) := equivFinOneCn1.symm ⁻¹' U₀
  let Θ₂ : ℂ × ℂ × ℂ → ℂ := Θ ∘ equivFinOneGraphArg.symm
  have hΘ_comp : Θ₂ ∘ equivFinOneGraphArg = Θ :=
    funext fun x ↦ congr_arg Θ (equivFinOneGraphArg.symm_apply_apply x)
  have hU_pre : equivFinOneCn1 ⁻¹' U = U₀ := by
    ext q
    simp [U]
  have hU_open : IsOpen U := hU₀.preimage equivFinOneCn1.symm.continuous
  have himg : equivFinOneCn1 '' graphedHypersurfaceTBar 1 Θ U₀ = graphedHypersurface Θ₂ U := by
    have h := equivFinOneCn1_image_graphedHypersurfaceTBar Θ₂ U
    rwa [hΘ_comp, hU_pre] at h
  have hp₂ : equivFinOneCn1 p ∈ graphedHypersurface Θ₂ U := by
    rw [← himg]
    exact mem_image_of_mem _ hp
  have hpt : conjPtC2 (equivFinOneCn1 p) = equivFinOneGraphArg (conjTBar 1 p) :=
    (equivFinOneGraphArg_conjTBar p).symm
  have hΘ₂ : AnalyticAt ℂ Θ₂ (conjPtC2 (equivFinOneCn1 p)) := by
    refine hΘ.comp_of_eq (equivFinOneGraphArg.symm.analyticAt _) ?_
    rw [hpt, equivFinOneGraphArg.symm_apply_apply]
  have hreal₂ : IsRealGraphingFunC2At Θ₂ (conjPtC2 (equivFinOneCn1 p)) := by
    rw [hpt, ← isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff, hΘ_comp]
    exact hreal
  have hlevi₂ : IsLeviNondegenerateC2At Θ₂ (conjPtC2 (equivFinOneCn1 p)) := by
    rw [hpt, ← isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff, hΘ_comp]
    exact hlevi
  rw [isSomePseudoSphericalAt_one_iff_isSphericalAt, himg,
    isSphericalAt_graphedHypersurface_iff_isSegreSphericalAt hU_open hp₂ hΘ₂ hreal₂ hlevi₂, hpt]

/-- **Intrinsic chart characterization of local sphericity ($n = 1$).** At any CR Levi
nondegenerate point $p \in M \setminus \Sigma_{\mathrm{LD}}(M)$ of a smooth real-analytic CR
hypersurface $M \subseteq (\mathrm{Fin}\, 1 \to \mathbb{C}) \times \mathbb{C}$, there exist a
continuous $\mathbb{C}$-linear automorphism $A$ of $\mathbb{C}^2$, a radius $r_0 > 0$, and a
holomorphic graphing function $\Theta$ on $\mathrm{ball}(0, r_0) \subseteq \mathbb{C}^3$
satisfying $\Theta(0) = 0$, the scalar intrinsic reality condition on $\mathrm{ball}(0, r_0)$, and
$\Delta_{(1)}(\Theta)(0) \ne 0$ such that $(M, p)$ (identified in $\mathbb{C}^2$ via
`equivFinOneCn1`) is locally spherical if and only if $\Theta$ is Segre spherical at $0$. -/
theorem IsRealAnalyticCRHypersurface.exists_chart_isSphericalAt_iff
    {M : Set ((Fin 1 → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface 1 M)
    {p : (Fin 1 → ℂ) × ℂ} (hp : p ∈ M \ crLeviDegenerateLocus M) :
    ∃ (A : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (r₀ : ℝ) (_ : 0 < r₀) (Θ : ℂ × ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ Θ (ball 0 r₀) ∧ Θ 0 = 0 ∧
      ({q | equivFinOneCn1 p + A.symm q ∈ equivFinOneCn1 '' M} ∩ ball 0 r₀ =
        graphedHypersurface Θ (ball 0 r₀)) ∧
      (∀ x ∈ ball (0 : ℂ × ℂ × ℂ) r₀, IsRealGraphingFunC2At Θ x) ∧
      IsLeviNondegenerateC2At Θ 0 ∧
      (IsSphericalAt (equivFinOneCn1 '' M) (equivFinOneCn1 p) ↔ IsSegreSphericalAt Θ 0) ∧
      (IsSomePseudoSphericalAt 1 M p ↔ IsSegreSphericalAt Θ 0) := by
  have hp_nd : IsCRLeviNondegenerateAt M p := mem_diff_crLeviDegenerateLocus_iff.mp hp
  obtain ⟨A₁, r₀, hr₀, _, Θ₁, _, _, hΘ₁_ball, hΘ₁_0, _, hM_gr, hΘ₁_real⟩ :=
    hM.exists_complexifiedGraphingChart hp_nd.mem
  let A₂ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := equivFinOneCn1.symm.trans (A₁.trans equivFinOneCn1)
  let Θ₂ : ℂ × ℂ × ℂ → ℂ := Θ₁ ∘ equivFinOneGraphArg.symm
  have hball_symm : ∀ x : ℂ × ℂ × ℂ, x ∈ ball 0 r₀ → equivFinOneGraphArg.symm x ∈ ball 0 r₀ := by
    intro x hx
    rw [mem_ball_zero_iff, norm_equivFinOneGraphArg_symm]
    exact mem_ball_zero_iff.mp hx
  have hΘ₂_ball : AnalyticOnNhd ℂ Θ₂ (ball 0 r₀) := fun x hx ↦
    (hΘ₁_ball _ (hball_symm x hx)).comp (equivFinOneGraphArg.symm.analyticAt x)
  have hΘ₂_0 : Θ₂ 0 = 0 := by
    change Θ₁ (equivFinOneGraphArg.symm 0) = 0
    rw [map_zero, hΘ₁_0]
  have hΘ₂_comp : Θ₂ ∘ equivFinOneGraphArg = Θ₁ :=
    funext fun x ↦ congr_arg Θ₁ (equivFinOneGraphArg.symm_apply_apply x)
  have hball_pre : equivFinOneCn1 ⁻¹' ball (0 : ℂ × ℂ) r₀ = ball 0 r₀ := by
    ext w
    simp only [mem_preimage, mem_ball_zero_iff, norm_equivFinOneCn1]
  have hM₂_gr : {q | equivFinOneCn1 p + A₂.symm q ∈ equivFinOneCn1 '' M} ∩ ball 0 r₀ =
      graphedHypersurface Θ₂ (ball 0 r₀) := by
    have himg := equivFinOneCn1_image_graphedHypersurfaceTBar Θ₂ (ball 0 r₀)
    rw [hΘ₂_comp, hball_pre, ← hM_gr] at himg
    rw [← himg]
    ext q
    constructor
    · rintro ⟨hqM, hqb⟩
      refine ⟨equivFinOneCn1.symm q, ⟨?_, ?_⟩, equivFinOneCn1.apply_symm_apply q⟩
      · change p + A₁.symm (equivFinOneCn1.symm q) ∈ M
        have hmap : equivFinOneCn1 (p + A₁.symm (equivFinOneCn1.symm q)) =
            equivFinOneCn1 p + A₂.symm q := map_add equivFinOneCn1 p _
        exact equivFinOneCn1.injective.mem_set_image.mp (hmap.symm ▸ hqM)
      · rwa [mem_ball_zero_iff, norm_equivFinOneCn1_symm, ← mem_ball_zero_iff]
    · rintro ⟨w, ⟨hwM, hwb⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change equivFinOneCn1 p + A₂.symm (equivFinOneCn1 w) ∈ equivFinOneCn1 '' M
        have hA₂ : A₂.symm (equivFinOneCn1 w) = equivFinOneCn1 (A₁.symm w) :=
          congr_arg (fun z ↦ equivFinOneCn1 (A₁.symm z)) (equivFinOneCn1.symm_apply_apply w)
        rw [hA₂, ← map_add]
        exact mem_image_of_mem _ hwM
      · rwa [mem_ball_zero_iff, norm_equivFinOneCn1, ← mem_ball_zero_iff]
  have hΘ₂_real : ∀ x ∈ ball (0 : ℂ × ℂ × ℂ) r₀, IsRealGraphingFunC2At Θ₂ x := fun x hx ↦ by
    have hr := hΘ₁_real (equivFinOneGraphArg.symm x) (hball_symm x hx)
    rw [← hΘ₂_comp, isRealGraphingFunCn1At_one_comp_equivFinOneGraphArg_iff,
      equivFinOneGraphArg.apply_symm_apply] at hr
    exact hr
  have h0_ball₁ : (0 : (Fin 1 → ℂ) × ℂ) ∈ ball 0 r₀ := mem_ball_self hr₀
  have h0_ball₃ : (0 : (Fin 1 → ℂ) × (Fin 2 → ℂ)) ∈ ball 0 r₀ := mem_ball_self hr₀
  have h0_gr₁ : (0 : (Fin 1 → ℂ) × ℂ) ∈ graphedHypersurfaceTBar 1 Θ₁ (ball 0 r₀) := by
    rw [mem_graphedHypersurfaceTBar_iff, conjTBar_zero]
    exact ⟨h0_ball₁, hΘ₁_0.symm⟩
  have haff_eq : (fun x ↦ A₁ (x - p)) '' M = {q | p + A₁.symm q ∈ M} := by
    ext q
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨w, hw, hwq⟩ ↦ by rw [← hwq]; simpa using hw,
      fun hq ↦ ⟨p + A₁.symm q, hq, by simp⟩⟩
  have hlevi₁ : IsLeviNondegenerateCn1At 1 Θ₁ 0 := by
    have hnd0 : IsCRLeviNondegenerateAt (graphedHypersurfaceTBar 1 Θ₁ (ball 0 r₀)) 0 := by
      rw [← hM_gr, ← haff_eq, isCRLeviNondegenerateAt_inter_open_iff isOpen_ball h0_ball₁]
      simpa using (isCRLeviNondegenerateAt_affine_image_iff A₁ p (M := M) (p := p)).mpr hp_nd
    have hiff := isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
      isOpen_ball h0_gr₁ (by simpa [conjTBar_zero] using hΘ₁_ball 0 h0_ball₃)
      (by simpa [conjTBar_zero] using hΘ₁_real 0 h0_ball₃)
    rw [conjTBar_zero] at hiff
    exact hiff.mp hnd0
  have hlevi₂ : IsLeviNondegenerateC2At Θ₂ 0 := by
    have h := (isLeviNondegenerateCn1At_one_comp_equivFinOneGraphArg_iff Θ₂ 0).mp
      (hΘ₂_comp.symm ▸ hlevi₁)
    rwa [map_zero] at h
  have hps_iff : IsSomePseudoSphericalAt 1 M p ↔ IsSegreSphericalAt Θ₂ 0 := by
    have h1 := isSomePseudoSphericalAt_affine_image_iff A₁ p (M := M) (p := p)
    simp only [sub_self, map_zero, haff_eq] at h1
    rw [← h1, ← isSomePseudoSphericalAt_inter_open_iff isOpen_ball h0_ball₁, hM_gr]
    have h2 := isSomePseudoSphericalAt_one_graphedHypersurfaceTBar_iff_isSegreSphericalAt
      isOpen_ball h0_gr₁ (by simpa [conjTBar_zero] using hΘ₁_ball 0 h0_ball₃)
      (by simpa [conjTBar_zero] using hΘ₁_real 0 h0_ball₃)
      (by simpa [conjTBar_zero] using hlevi₁)
    rwa [conjTBar_zero, map_zero] at h2
  refine ⟨A₂, r₀, hr₀, Θ₂, hΘ₂_ball, hΘ₂_0, hM₂_gr, hΘ₂_real, hlevi₂, ?_, hps_iff⟩
  rwa [← isSomePseudoSphericalAt_one_iff_isSphericalAt]

/-- **Intrinsic chart characterization of local pseudosphericity ($n \ge 2$).** At any CR Levi
nondegenerate point $p \in M \setminus \Sigma_{\mathrm{LD}}(M)$ of a smooth real-analytic CR
hypersurface $M \subseteq (\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$ with $n \ge 2$, in
any complex-affine graphing chart $(A, r_0, \Theta)$ at $p$, one has $\Delta_n(\Theta)(0) \ne 0$
and $M$ is locally pseudospherical at $p$ if and only if $\Theta$ is Segre--Hachtroudi flat at
$0$. -/
theorem IsRealAnalyticCRHypersurface.isSomePseudoSphericalAt_iff_of_chart
    {n : ℕ} (hn : 2 ≤ n) {M : Set ((Fin n → ℂ) × ℂ)} {p : (Fin n → ℂ) × ℂ}
    (h_nd : p ∈ M \ crLeviDegenerateLocus M)
    {A : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    (hΘ_ball : AnalyticOnNhd ℂ Θ (ball 0 r₀)) (hΘ0 : Θ 0 = 0)
    (hM_gr : {q | p + A.symm q ∈ M} ∩ ball 0 r₀ = graphedHypersurfaceTBar n Θ (ball 0 r₀))
    (hΘ_real : ∀ x ∈ ball (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) r₀, IsRealGraphingFunCn1At n Θ x) :
    IsLeviNondegenerateCn1At n Θ 0 ∧
      (IsSomePseudoSphericalAt n M p ↔ IsSegreHachtroudiFlatAt n Θ 0) := by
  have hp_nd : IsCRLeviNondegenerateAt M p := mem_diff_crLeviDegenerateLocus_iff.mp h_nd
  have h0_ball₁ : (0 : (Fin n → ℂ) × ℂ) ∈ ball 0 r₀ := mem_ball_self hr₀
  have h0_ball₂ : (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) ∈ ball 0 r₀ := mem_ball_self hr₀
  have h0_gr : (0 : (Fin n → ℂ) × ℂ) ∈ graphedHypersurfaceTBar n Θ (ball 0 r₀) := by
    rw [mem_graphedHypersurfaceTBar_iff, conjTBar_zero]
    exact ⟨h0_ball₁, hΘ0.symm⟩
  have haff_eq : (fun x ↦ A (x - p)) '' M = {q | p + A.symm q ∈ M} := by
    ext q
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨w, hw, hwq⟩ ↦ by rw [← hwq]; simpa using hw,
      fun hq ↦ ⟨p + A.symm q, hq, by simp⟩⟩
  have hlevi0 : IsLeviNondegenerateCn1At n Θ 0 := by
    have hnd0 : IsCRLeviNondegenerateAt (graphedHypersurfaceTBar n Θ (ball 0 r₀)) 0 := by
      rw [← hM_gr, ← haff_eq, isCRLeviNondegenerateAt_inter_open_iff isOpen_ball h0_ball₁]
      simpa using (isCRLeviNondegenerateAt_affine_image_iff A p (M := M) (p := p)).mpr hp_nd
    have hiff := isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
      isOpen_ball h0_gr (by simpa [conjTBar_zero] using hΘ_ball 0 h0_ball₂)
      (by simpa [conjTBar_zero] using hΘ_real 0 h0_ball₂)
    rw [conjTBar_zero] at hiff
    exact hiff.mp hnd0
  refine ⟨hlevi0, ?_⟩
  have h1 := isSomePseudoSphericalAt_affine_image_iff A p (M := M) (p := p)
  simp only [sub_self, map_zero, haff_eq] at h1
  rw [← h1, ← isSomePseudoSphericalAt_inter_open_iff isOpen_ball h0_ball₁, hM_gr]
  have h2 := isSomePseudoSphericalAt_graphedHypersurfaceTBar_iff_isSegreHachtroudiFlatAt hn
    isOpen_ball h0_gr (by simpa [conjTBar_zero] using hΘ_ball 0 h0_ball₂)
    (by simpa [conjTBar_zero] using hΘ_real 0 h0_ball₂)
    (by simpa [conjTBar_zero] using hlevi0)
  rwa [conjTBar_zero] at h2

/-- Existence form of `isSomePseudoSphericalAt_iff_of_chart` ($n \ge 2$) combining
`exists_complexifiedGraphingChart` with the Segre--Hachtroudi flatness criterion. -/
theorem IsRealAnalyticCRHypersurface.exists_chart_isSomePseudoSphericalAt_iff
    {n : ℕ} (hn : 2 ≤ n) {M : Set ((Fin n → ℂ) × ℂ)} (hM : IsRealAnalyticCRHypersurface n M)
    {p : (Fin n → ℂ) × ℂ} (hp : p ∈ M \ crLeviDegenerateLocus M) :
    ∃ (A : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ)) (r₀ : ℝ) (_ : 0 < r₀)
      (Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ),
      AnalyticOnNhd ℂ Θ (ball 0 r₀) ∧ Θ 0 = 0 ∧
      ({q | p + A.symm q ∈ M} ∩ ball 0 r₀ = graphedHypersurfaceTBar n Θ (ball 0 r₀)) ∧
      (∀ x ∈ ball (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ)) r₀, IsRealGraphingFunCn1At n Θ x) ∧
      IsLeviNondegenerateCn1At n Θ 0 ∧
      (IsSomePseudoSphericalAt n M p ↔ IsSegreHachtroudiFlatAt n Θ 0) := by
  obtain ⟨A, r₀, hr₀, _, Θ, _, _, hΘ_ball, hΘ0, _, hM_gr, hΘ_real⟩ :=
    hM.exists_complexifiedGraphingChart hp.1
  obtain ⟨hlevi0, hiff⟩ :=
    IsRealAnalyticCRHypersurface.isSomePseudoSphericalAt_iff_of_chart
      hn hp hr₀ hΘ_ball hΘ0 hM_gr hΘ_real
  exact ⟨A, r₀, hr₀, Θ, hΘ_ball, hΘ0, hM_gr, hΘ_real, hlevi0, hiff⟩

end ChartCorollaries

end TauCeti
