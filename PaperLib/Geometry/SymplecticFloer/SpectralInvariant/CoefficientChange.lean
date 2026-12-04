module

public import PaperLib.Geometry.SymplecticFloer.SpectralInvariant.Basic
public import TauCeti.RingTheory.NovikovModule.MapRange

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coefficient Change, Rational Stabilization, and Prime Reductions of Spectral Invariants

For a ring homomorphism $\rho \colon R \to R'$ and completed Novikov modules
`TauCeti.NovikovModule R F`, coefficient change `TauCeti.NovikovModule.mapRange ρ` preserves action
sublevels (`actionLevel_mapRange_le`, with equality when $\rho$ is injective) and induces
$\rho$-semilinear maps on sublevel Floer homology `filteredHomologyMapRange` and total homology
`homologyMapRange`. This module establishes:

- **Coefficient-change monotonicity** (`spectralInvariant_homologyMapRange_le`): for any ring
  homomorphism $\rho \colon R \to R'$ intertwining differentials $d$ and $d'$,
  $\rho(d', F; \rho_* \alpha) \le \rho(d, F; \alpha)$.
- **Additive retractions and field-extension invariance**
  (`spectralInvariant_eq_of_ringHom_field`): for any field extension $K \hookrightarrow L$ (in
  particular $\mathbb{Q} \hookrightarrow K$ for any field $K$ of characteristic zero),
  $\rho(d_L, F; j_* \alpha) = \rho(d_K, F; \alpha)$ on supported kernel differentials, proved via a
  $K$-linear retraction $\pi \colon L \to K$ satisfying $\pi(1) = 1$.
- **Integral-to-rational denominator-clearing stabilization**
  (`iInf_pnat_smul_spectralInvariant_eq_rat`, `exists_pnat_smul_spectralInvariant_eq_rat`,
  `exists_pnat_smul_spectralInvariant_eq_rat_of_finite`):
  on finitely supported cycle/boundary differentials (including all finite-generator Novikov
  complexes and graded monotone Floer pieces),
  $\inf_{k \in \mathbb{N}_+} \rho(d_{\mathbb{Z}}, F; k \cdot \alpha) =
  \rho(d_{\mathbb{Q}}, F; \iota_* \alpha)$, attained at a single $k \in \mathbb{N}_+$ whenever a
  rational cycle attains $\rho(d_{\mathbb{Q}}, F; \iota_* \alpha)$ (in particular whenever
  `Finite S`).
- **Prime-reduction bounds and refinements** (`spectralInvariant_zmod_le_iInf_not_dvd`,
  `iInf_prime_spectralInvariant_zmod_le_rat`, `sSup_prime_spectralInvariant_zmod_le_int`):
  non-divisible multiple bounds modulo primes $p$ and comparisons across all primes.
- **Torsion-gap counterexample** (`coeffGapPotential`, `coeffGapKernel`,
  `spectralInvariant_rat_lt_int_coeffGap`): an explicit $3$-generator supported kernel differential
  with finite spectral invariants $\rho_{\mathbb{Q}}([e_1]) = 0 < 1 = \rho_{\mathbb{Z}}([e_1])$ and
  $\rho_{\mathbb{Z}}(2 \cdot [e_1]) = 0$.

## Main declarations

- `TauCeti.NovikovModule.actionLevel_mapRange_le`,
  `TauCeti.NovikovModule.actionLevel_mapRange_eq_of_injective`,
  `TauCeti.NovikovModule.mapRange_mem_actionSublevel`:
  action-level and sublevel behavior of `mapRange`.
- `TauCeti.NovikovModule.filteredHomologyMapRange`,
  `TauCeti.NovikovModule.homologyMapRange`,
  `TauCeti.NovikovModule.filteredToHomology_comp_filteredHomologyMapRange`,
  `TauCeti.NovikovModule.spectralInvariant_homologyMapRange_le`:
  $\rho$-semilinear homology functoriality and coefficient-change monotonicity.
- `TauCeti.NovikovModule.mapAddHom`,
  `TauCeti.NovikovModule.mapAddHom_kernelMap`,
  `TauCeti.NovikovModule.spectralInvariant_eq_of_ringHom_field`:
  additive coefficient projection on supported kernels and characteristic-zero field invariance.
- `TauCeti.NovikovModule.iInf_pnat_smul_spectralInvariant_eq_rat`,
  `TauCeti.NovikovModule.exists_pnat_smul_spectralInvariant_eq_rat`,
  `TauCeti.NovikovModule.exists_pnat_smul_spectralInvariant_eq_rat_of_finite`:
  integral-to-rational stabilization and attainment by denominator clearing.
- `TauCeti.NovikovModule.spectralInvariant_zmod_le_iInf_not_dvd`,
  `TauCeti.NovikovModule.lt_iInf_not_dvd_of_zmod_lt_rat`,
  `TauCeti.NovikovModule.iInf_pnat_lt_iInf_not_dvd_of_rat_lt_zmod`,
  `TauCeti.NovikovModule.iInf_prime_spectralInvariant_zmod_le_rat`,
  `TauCeti.NovikovModule.sSup_prime_spectralInvariant_zmod_le_int`:
  prime-characteristic bounds and refinement dichotomy.
- `TauCeti.NovikovModule.coeffGapPotential`,
  `TauCeti.NovikovModule.coeffGapKernel`,
  `TauCeti.NovikovModule.spectralInvariant_rat_lt_int_coeffGap`:
  explicit $3$-generator torsion-gap counterexample with $\rho_{\mathbb{Q}}([e_1]) = 0 < 1 =
  \rho_{\mathbb{Z}}([e_1])$.
-/

public section

noncomputable section

open Function Set

namespace TauCeti.NovikovModule

/-! ### Action levels and sublevel functoriality under `mapRange` -/

section ActionLevelMapRange

variable {R R' S : Type*} [Semiring R] [Semiring R'] {F : S → ℝ}

/-- Coefficient change along a ring homomorphism does not increase `actionLevel`:
$\ell_F(\rho_* a) \le \ell_F(a)$. -/
theorem actionLevel_mapRange_le (ρ : R →+* R') (a : NovikovModule R F) :
    actionLevel (mapRange ρ a) ≤ actionLevel a := by
  rw [actionLevel_def (mapRange ρ a), sSup_le_iff]
  rintro _ ⟨s, hs, rfl⟩
  exact le_actionLevel_of_ne_zero fun h ↦ hs (by simp [h])

/-- Coefficient change along an injective ring homomorphism preserves `actionLevel`:
$\ell_F(\rho_* a) = \ell_F(a)$. -/
theorem actionLevel_mapRange_eq_of_injective {ρ : R →+* R'} (hρ : Injective ρ)
    (a : NovikovModule R F) : actionLevel (mapRange ρ a) = actionLevel a := by
  have hsupp : Function.support (mapRange ρ a).val = Function.support a.val := by
    ext s
    simp only [Function.mem_support, mapRange_apply_val]
    exact ⟨fun h ha ↦ h (by simp [ha]), fun ha h ↦ ha (hρ (by simpa using h))⟩
  rw [actionLevel_def, actionLevel_def, hsupp]

end ActionLevelMapRange

section HomologyMapRange

variable {R R' S : Type*} [Ring R] [Ring R'] {F : S → ℝ}

/-- Coefficient change preserves action sublevels $\mathcal{F}^{\le c}_R(F) \to
\mathcal{F}^{\le c}_{R'}(F)$. -/
theorem mapRange_mem_actionSublevel (ρ : R →+* R') {c : ℝ} {a : NovikovModule R F}
    (ha : a ∈ actionSublevel R F c) : mapRange ρ a ∈ actionSublevel R' F c :=
  mapRange_mem_potentialFiltration ρ ha

/-- Semilinear map induced by `mapRange ρ` on sublevel Floer homology
$\mathrm{HF}^{\le c}(d, F) \to \mathrm{HF}^{\le c}(d', F)$ when $\rho_* \circ d = d' \circ \rho_*$.
-/
def filteredHomologyMapRange (ρ : R →+* R')
    (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) (c : ℝ) :
    FilteredHomology d c →ₛₗ[ρ] FilteredHomology d' c :=
  Submodule.mapQ (sublevelBoundariesInCycles d c) (sublevelBoundariesInCycles d' c)
    ((mapRange ρ).restrict (p := sublevelCycles d c) (q := sublevelCycles d' c) fun z hz ↦
      ⟨LinearMap.mem_ker.mpr <| by
        rw [← hcomm z, LinearMap.mem_ker.mp hz.1, map_zero],
       mapRange_mem_actionSublevel ρ hz.2⟩)
    (fun _ hz ↦ by
      obtain ⟨x, hx, hdx⟩ := mem_sublevelBoundaries.mp hz
      exact mem_sublevelBoundaries.mpr ⟨mapRange ρ x, mapRange_mem_actionSublevel ρ hx,
        by rw [← hcomm x, hdx]; rfl⟩)

/-- Evaluation of `filteredHomologyMapRange` on the quotient class of a sublevel cycle. -/
@[simp]
theorem filteredHomologyMapRange_mk (ρ : R →+* R')
    (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) (c : ℝ) (z : sublevelCycles d c) :
    filteredHomologyMapRange ρ d d' hcomm c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨mapRange ρ z, ⟨LinearMap.mem_ker.mpr <| by
        rw [← hcomm z, LinearMap.mem_ker.mp z.2.1, map_zero],
        mapRange_mem_actionSublevel ρ z.2.2⟩⟩ := by
  rfl

/-- Semilinear map induced by `mapRange ρ` on total homology $H(d) \to H(d')$ when
$\rho_* \circ d = d' \circ \rho_*$. -/
def homologyMapRange (ρ : R →+* R')
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F}
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) :
    d.homology hd →ₛₗ[ρ] d'.homology hd' :=
  Submodule.mapQ d.boundariesInKer d'.boundariesInKer
    ((mapRange ρ).restrict (p := LinearMap.ker d) (q := LinearMap.ker d') fun z hz ↦
      LinearMap.mem_ker.mpr <| by rw [← hcomm z, LinearMap.mem_ker.mp hz, map_zero])
    (fun _ ⟨x, hx⟩ ↦ ⟨mapRange ρ x, by rw [← hcomm x, hx]; rfl⟩)

/-- Evaluation of `homologyMapRange` on the quotient class of a cycle. -/
@[simp]
theorem homologyMapRange_mk (ρ : R →+* R')
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F}
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) (z : LinearMap.ker d) :
    homologyMapRange ρ hd hd' hcomm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨mapRange ρ z, LinearMap.mem_ker.mpr <| by
        rw [← hcomm z, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  rfl

/-- Evaluation of `homologyMapRange` on `d.homologyπ hd z`. -/
theorem homologyMapRange_homologyπ (ρ : R →+* R')
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F}
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) (z : LinearMap.ker d) :
    homologyMapRange ρ hd hd' hcomm (d.homologyπ hd z) =
      d'.homologyπ hd' ⟨mapRange ρ z, LinearMap.mem_ker.mpr <| by
        rw [← hcomm z, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  rw [LinearMap.homologyπ_apply, homologyMapRange_mk, LinearMap.homologyπ_apply]

/-- Naturality $\iota_c \circ \rho_{*, c} = \rho_* \circ \iota_c$ between filtered and total
homology under coefficient change. -/
theorem filteredToHomology_comp_filteredHomologyMapRange (ρ : R →+* R')
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F}
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) (c : ℝ) :
    (filteredToHomology hd' c).comp (filteredHomologyMapRange ρ d d' hcomm c) =
      (homologyMapRange ρ hd hd' hcomm).comp (filteredToHomology hd c) := by
  ext z; simp

/-- Naturality $\iota_{c, c'} \circ \rho_{*, c} = \rho_{*, c'} \circ \iota_{c, c'}$ of persistence
maps under coefficient change. -/
theorem filteredPersistenceMap_comp_filteredHomologyMapRange (ρ : R →+* R')
    (d : NovikovModule R F →ₗ[R] NovikovModule R F)
    (d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) {c c' : ℝ} (hcc' : c ≤ c') :
    (filteredPersistenceMap d' hcc').comp (filteredHomologyMapRange ρ d d' hcomm c) =
      (filteredHomologyMapRange ρ d d' hcomm c').comp (filteredPersistenceMap d hcc') := by
  ext z; simp

/-- **Coefficient-change monotonicity of spectral invariants:** for any ring homomorphism
$\rho \colon R \to R'$ intertwining differentials $d$ and $d'$,
$\rho(d', F; \rho_* \alpha) \le \rho(d, F; \alpha)$. -/
theorem spectralInvariant_homologyMapRange_le (ρ : R →+* R')
    {d : NovikovModule R F →ₗ[R] NovikovModule R F}
    {d' : NovikovModule R' F →ₗ[R'] NovikovModule R' F}
    (hd : d ∘ₗ d = 0) (hd' : d' ∘ₗ d' = 0)
    (hcomm : ∀ a, mapRange ρ (d a) = d' (mapRange ρ a)) (α : d.homology hd) :
    spectralInvariant d' hd' (homologyMapRange ρ hd hd' hcomm α) ≤
      spectralInvariant d hd α := by
  rw [spectralInvariant_def d hd α, le_sInf_iff]
  rintro _ ⟨z, rfl, rfl⟩
  rw [homologyMapRange_homologyπ]
  exact (spectralInvariant_le_actionLevel hd' _).trans (actionLevel_mapRange_le ρ z.val)

end HomologyMapRange

/-! ### Additive coefficient retractions and characteristic-zero field invariance -/

section AdditiveCoefficientProjection

variable {K R S : Type*} [Ring K] [Ring R] {F : S → ℝ}

/-- Coefficientwise application of an additive homomorphism $\pi \colon R \to+ K$ on completed
combinations `NovikovModule R F →+ NovikovModule K F`. -/
def mapAddHom (π : R →+ K) : NovikovModule R F →+ NovikovModule K F where
  toFun a := ⟨π ∘ a.val, comp_mem (map_zero π) a.property⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero π
  map_add' a b := Subtype.ext <| funext fun s ↦ map_add π (a.val s) (b.val s)

/-- Evaluation of `mapAddHom π` at a generator $s \in S$. -/
@[simp]
theorem mapAddHom_apply_val (π : R →+ K) (a : NovikovModule R F) (s : S) :
    (mapAddHom π a).val s = π (a.val s) := by
  rfl

/-- Applying `mapAddHom π` does not increase `actionLevel`. -/
theorem actionLevel_mapAddHom_le (π : R →+ K) (a : NovikovModule R F) :
    actionLevel (mapAddHom (F := F) π a) ≤ actionLevel a := by
  rw [actionLevel_def (mapAddHom π a), sSup_le_iff]
  rintro _ ⟨s, hs, rfl⟩
  exact le_actionLevel_of_ne_zero fun h ↦ hs (by simp [h])

/-- If $\pi \colon R \to+ K$ is left-inverse to $\rho \colon K \to+* R$, then `mapAddHom π` is a
left inverse to `mapRange ρ`. -/
@[simp]
theorem mapAddHom_mapRange (ρ : K →+* R) (π : R →+ K) (hπ : ∀ k : K, π (ρ k) = k)
    (a : NovikovModule K F) :
    mapAddHom π (mapRange ρ a) = a := by
  ext s
  simp [hπ]

/-- An additive map $\pi \colon R \to+ K$ satisfying $\pi(r \cdot \rho(k)) = \pi(r) \cdot k$
commutes with any supported kernel map whose coefficients come from $K$ via $\rho$. -/
theorem mapAddHom_kernelMap (ρ : K →+* R) (π : R →+ K)
    (hπ_mul : ∀ (r : R) (k : K), π (r * ρ k) = π r * k)
    {S₁ S₀ : Type*} {F₁ : S₁ → ℝ} {F₀ : S₀ → ℝ} {C C' : ℝ}
    {m : S₁ → S₀ → K}
    (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C)
    (hmfin : ∀ p₁, m p₁ ∈ NovikovModule K F₀)
    (hmR : ∀ p₁ p₀, ρ (m p₁ p₀) ≠ 0 → F₀ p₀ ≤ F₁ p₁ + C')
    (hmfinR : ∀ p₁, (fun p₀ ↦ ρ (m p₁ p₀)) ∈ NovikovModule R F₀)
    (a : NovikovModule R F₁) :
    mapAddHom π (kernelMap hmR hmfinR a) = kernelMap hm hmfin (mapAddHom π a) := by
  ext p₀
  simp only [mapAddHom_apply_val, kernelMap_apply_val]
  have hfin : (Function.support fun p₁ ↦ a.val p₁ * ρ (m p₁ p₀)).Finite :=
    finite_support_mul_kernelMap hmR a p₀
  rw [map_finsum π hfin]
  exact finsum_congr fun p₁ ↦ hπ_mul (a.val p₁) (m p₁ p₀)

/-- **Field-extension invariance of spectral invariants:** for any field extension
$K \hookrightarrow L$ and any supported kernel differential $d_K = \mathrm{kernelMap}(m)$
transported to $L$ along $\rho \colon K \to+* L$, every homology class $\alpha \in H(d_K)$
satisfies $\rho(d_L, F; \rho_* \alpha) = \rho(d_K, F; \alpha)$. -/
theorem spectralInvariant_eq_of_ringHom_field {F_base L S : Type*} [Field F_base] [Field L]
    (ρ : F_base →+* L) {F : S → ℝ} {C C' : ℝ} {m : S → S → F_base}
    (hm : ∀ p₁ p₀, m p₁ p₀ ≠ 0 → F p₀ ≤ F p₁ + C)
    (hmfin : ∀ p₁, m p₁ ∈ NovikovModule F_base F)
    (hmL : ∀ p₁ p₀, ρ (m p₁ p₀) ≠ 0 → F p₀ ≤ F p₁ + C')
    (hmfinL : ∀ p₁, (fun p₀ ↦ ρ (m p₁ p₀)) ∈ NovikovModule L F)
    (hd : kernelMap hm hmfin ∘ₗ kernelMap hm hmfin = 0)
    (hdL : kernelMap hmL hmfinL ∘ₗ kernelMap hmL hmfinL = 0)
    (α : (kernelMap hm hmfin).homology hd) :
    spectralInvariant (kernelMap hmL hmfinL) hdL
      (homologyMapRange ρ hd hdL (fun a ↦ mapRange_kernelMap ρ hm hmfin hmL hmfinL a) α) =
      spectralInvariant (kernelMap hm hmfin) hd α := by
  let _ : Algebra F_base L := ρ.toAlgebra
  have hcomm : ∀ a, mapRange ρ (kernelMap hm hmfin a) = kernelMap hmL hmfinL (mapRange ρ a) :=
    fun a ↦ mapRange_kernelMap ρ hm hmfin hmL hmfinL a
  refine le_antisymm (spectralInvariant_homologyMapRange_le ρ hd hdL hcomm α) ?_
  -- Construct an `F_base`-linear retraction `πL : L →ₗ[F_base] F_base` with `πL 1 = 1`.
  let spanOne : Submodule F_base L := Submodule.span F_base {(1 : L)}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl spanOne
  let toSpan : F_base →ₗ[F_base] spanOne :=
    (LinearMap.toSpanSingleton F_base L (1 : L)).codRestrict spanOne fun c ↦
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have htoSpan_bij : Bijective toSpan := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hsmul : (x : F_base) • (1 : L) = (y : F_base) • (1 : L) := congrArg Subtype.val hxy
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at hsmul
      exact ρ.injective hsmul
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨c, rfl⟩
  let eOne : F_base ≃ₗ[F_base] spanOne := LinearEquiv.ofBijective toSpan htoSpan_bij
  let πL : L →ₗ[F_base] F_base := eOne.symm.toLinearMap.comp (spanOne.projectionOnto W hW)
  have hπ1 : πL 1 = 1 := by
    have hmem : (1 : L) ∈ spanOne := Submodule.mem_span_singleton_self 1
    have hproj : spanOne.projectionOnto W hW 1 = ⟨1, hmem⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨1, hmem⟩
    have he : eOne 1 = ⟨1, hmem⟩ := by
      apply Subtype.ext
      change (1 : F_base) • (1 : L) = 1
      exact one_smul F_base (1 : L)
    calc
      πL 1 = eOne.symm (spanOne.projectionOnto W hW 1) := rfl
      _ = eOne.symm ⟨1, hmem⟩ := by rw [hproj]
      _ = eOne.symm (eOne 1) := by rw [← he]
      _ = 1 := eOne.symm_apply_apply 1
  let π : L →+ F_base := πL.toAddMonoidHom
  have hπ_rho : ∀ k : F_base, π (ρ k) = k := fun k ↦ by
    change πL (algebraMap F_base L k) = k
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]
  have hπ_mul : ∀ (r : L) (k : F_base), π (r * ρ k) = π r * k := fun r k ↦ by
    change πL (r * algebraMap F_base L k) = πL r * k
    rw [mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [← EReal.le_of_forall_lt_iff_le]
  intro u hu
  obtain ⟨zL, hzL_eq, hzL_lt⟩ := exists_homologyπ_eq_and_actionLevel_lt hu
  obtain ⟨zK, rfl⟩ := (kernelMap hm hmfin).homologyπ_surjective hd α
  rw [homologyMapRange_homologyπ] at hzL_eq
  have hdiff_mem : zL.val - mapRange ρ zK.val ∈ LinearMap.range (kernelMap hmL hmfinL) := by
    have hzero : (kernelMap hmL hmfinL).homologyπ hdL
        (zL - ⟨mapRange ρ zK.val, LinearMap.mem_ker.mpr <| by
          rw [← hcomm zK.val, LinearMap.mem_ker.mp zK.2, map_zero]⟩) = 0 := by
      rw [map_sub, hzL_eq, sub_self]
    exact ((kernelMap hmL hmfinL).homologyπ_eq_zero_iff hdL _).mp hzero
  obtain ⟨wL, hwL⟩ := hdiff_mem
  have hπ_ker : kernelMap hm hmfin (mapAddHom π zL.val) = 0 := by
    rw [← mapAddHom_kernelMap ρ π hπ_mul hm hmfin hmL hmfinL zL.val,
      LinearMap.mem_ker.mp zL.2, map_zero]
  let zK' : LinearMap.ker (kernelMap hm hmfin) :=
    ⟨mapAddHom π zL.val, LinearMap.mem_ker.mpr hπ_ker⟩
  have hzK'_class : (kernelMap hm hmfin).homologyπ hd zK' =
      (kernelMap hm hmfin).homologyπ hd zK := by
    rw [← sub_eq_zero, ← map_sub, (kernelMap hm hmfin).homologyπ_eq_zero_iff hd]
    refine ⟨mapAddHom π wL, ?_⟩
    rw [← mapAddHom_kernelMap ρ π hπ_mul hm hmfin hmL hmfinL wL, hwL, map_sub,
      mapAddHom_mapRange ρ π hπ_rho zK.val]
    rfl
  exact ((spectralInvariant_le_actionLevel_of_eq hzK'_class).trans
    (actionLevel_mapAddHom_le π zL.val)).trans hzL_lt.le

end AdditiveCoefficientProjection

/-! ### Integral-to-rational stabilization by denominator clearing -/

section IntToRatStabilization

/-- Positive integer multiple of a pair of finitely supported rational functions lifts to finitely
supported integer functions via the least common multiple of denominators. -/
private lemma exists_pnat_finsupp_int_lift {S : Type*} (y b : S →₀ ℚ) :
    ∃ k : ℕ+, ∃ yZ bZ : S →₀ ℤ,
      Finsupp.mapRange (Int.castRingHom ℚ) (map_zero _) yZ = (k : ℕ) • y ∧
        Finsupp.mapRange (Int.castRingHom ℚ) (map_zero _) bZ = (k : ℕ) • b := by
  classical
  let supp : Finset S := y.support ∪ b.support
  let K : ℕ := supp.lcm fun s ↦ (y s).den * (b s).den
  have hK_pos : 0 < K := by
    refine Nat.pos_of_ne_zero fun hzero ↦ ?_
    rw [Finset.lcm_eq_zero_iff] at hzero
    obtain ⟨s, -, hs⟩ := hzero
    exact mul_ne_zero (Rat.den_nz (y s)) (Rat.den_nz (b s)) hs
  let k : ℕ+ := ⟨K, hK_pos⟩
  have hy_int : ∀ s, ∃ m : ℤ, (m : ℚ) = (K : ℚ) * y s := by
    intro s
    by_cases hs : s ∈ supp
    · have hdvd : (y s).den ∣ K :=
        dvd_trans (dvd_mul_right (y s).den (b s).den) (Finset.dvd_lcm hs)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(y s).num * q, ?_⟩
      have hden := Rat.mul_den_eq_num (y s)
      push_cast [hq]
      calc
        ((y s).num : ℚ) * (q : ℚ) = (y s * ((y s).den : ℚ)) * (q : ℚ) := by rw [hden]
        _ = ((y s).den : ℚ) * (q : ℚ) * y s := by ring
    · have hys : y s = 0 := by
        by_contra hne
        exact hs (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne))
      exact ⟨0, by simp [hys]⟩
  have hb_int : ∀ s, ∃ m : ℤ, (m : ℚ) = (K : ℚ) * b s := by
    intro s
    by_cases hs : s ∈ supp
    · have hdvd : (b s).den ∣ K :=
        dvd_trans (dvd_mul_left (b s).den (y s).den) (Finset.dvd_lcm hs)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(b s).num * q, ?_⟩
      have hden := Rat.mul_den_eq_num (b s)
      push_cast [hq]
      calc
        ((b s).num : ℚ) * (q : ℚ) = (b s * ((b s).den : ℚ)) * (q : ℚ) := by rw [hden]
        _ = ((b s).den : ℚ) * (q : ℚ) * b s := by ring
    · have hbs : b s = 0 := by
        by_contra hne
        exact hs (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne))
      exact ⟨0, by simp [hbs]⟩
  choose fy hfy using hy_int
  choose fb hfb using hb_int
  have hfy_supp : ∀ s ∉ y.support, fy s = 0 := by
    intro s hs
    have h0 : (fy s : ℚ) = 0 := by
      rw [hfy s, Finsupp.notMem_support_iff.mp hs, mul_zero]
    exact Int.cast_eq_zero.mp h0
  have hfb_supp : ∀ s ∉ b.support, fb s = 0 := by
    intro s hs
    have h0 : (fb s : ℚ) = 0 := by
      rw [hfb s, Finsupp.notMem_support_iff.mp hs, mul_zero]
    exact Int.cast_eq_zero.mp h0
  let yZ : S →₀ ℤ := Finsupp.onFinset y.support fy fun s hs ↦ by
    by_contra hnot; exact hs (hfy_supp s hnot)
  let bZ : S →₀ ℤ := Finsupp.onFinset b.support fb fun s hs ↦ by
    by_contra hnot; exact hs (hfb_supp s hnot)
  refine ⟨k, yZ, bZ, ?_, ?_⟩
  · ext s
    change (fy s : ℚ) = (K : ℚ) * y s
    exact hfy s
  · ext s
    change (fb s : ℚ) = (K : ℚ) * b s
    exact hfb s

/-- Lower bound $\rho_{\mathbb{Q}}(\iota_* \alpha) \le \inf_{k \in \mathbb{N}_+}
\rho_{\mathbb{Z}}(k \cdot \alpha)$ holds unconditionally on every Novikov module without any
finiteness assumption. -/
theorem spectralInvariant_rat_le_iInf_pnat_smul {S : Type*} {F : S → ℝ}
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (α : dZ.homology hdZ) :
    spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α) ≤
      ⨅ k : ℕ+, spectralInvariant dZ hdZ ((k : ℕ) • α) := by
  refine le_iInf fun k ↦ ?_
  rw [← EReal.le_of_forall_lt_iff_le]
  intro u hu
  obtain ⟨z, hzeq, hzlt⟩ := exists_homologyπ_eq_and_actionLevel_lt hu
  have hk_ne : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hk_inv_ne : (((k : ℕ) : ℚ)⁻¹) ≠ 0 := inv_ne_zero hk_ne
  let yQ : NovikovModule ℚ F :=
    (((k : ℕ) : ℚ)⁻¹) • mapRange (Int.castRingHom ℚ) z.val
  have hyQ_ker : dQ yQ = 0 := by
    simp only [yQ, map_smul, ← hcomm z.val, LinearMap.mem_ker.mp z.2, map_zero, smul_zero]
  have hyQ_class : dQ.homologyπ hdQ ⟨yQ, LinearMap.mem_ker.mpr hyQ_ker⟩ =
      homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α := by
    have hmul : ((k : ℕ) : ℚ) • dQ.homologyπ hdQ ⟨yQ, LinearMap.mem_ker.mpr hyQ_ker⟩ =
        ((k : ℕ) : ℚ) • homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α := by
      rw [← map_smul]
      have hsub : ((k : ℕ) : ℚ) • (⟨yQ, LinearMap.mem_ker.mpr hyQ_ker⟩ : LinearMap.ker dQ) =
          ⟨mapRange (Int.castRingHom ℚ) z.val, LinearMap.mem_ker.mpr <| by
            rw [← hcomm z.val, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
        ext s
        simp [yQ, hk_ne]
      rw [hsub, ← homologyMapRange_homologyπ (Int.castRingHom ℚ) hdZ hdQ hcomm,
        hzeq, map_nsmul, Nat.cast_smul_eq_nsmul]
    have hinv := congrArg (fun v ↦ (((k : ℕ) : ℚ)⁻¹) • v) hmul
    simpa [smul_smul, hk_ne] using hinv
  have hyQ_lev : actionLevel yQ = actionLevel z.val := by
    rw [actionLevel_smul_eq_of_nonZeroDivisor hk_inv_ne,
      actionLevel_mapRange_eq_of_injective (ρ := Int.castRingHom ℚ) Int.cast_injective]
  exact ((spectralInvariant_le_actionLevel_of_eq hyQ_class).trans_eq hyQ_lev).trans hzlt.le

private lemma exists_pnat_int_cycle_eq_actionLevel {S : Type*} {F : S → ℝ}
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (hfinQ : ∀ w : NovikovModule ℚ F, w ∈ LinearMap.range (ofFinsupp F))
    {α : dZ.homology hdZ} {yQ : LinearMap.ker dQ}
    (hyQ_eq : dQ.homologyπ hdQ yQ = homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α) :
    ∃ (k : ℕ+) (yZ : LinearMap.ker dZ),
      dZ.homologyπ hdZ yZ = (k : ℕ) • α ∧ actionLevel yZ.val = actionLevel yQ.val := by
  obtain ⟨xZ, rfl⟩ := dZ.homologyπ_surjective hdZ α
  rw [homologyMapRange_homologyπ] at hyQ_eq
  have hdiff : mapRange (Int.castRingHom ℚ) xZ.val - yQ.val ∈ LinearMap.range dQ := by
    refine (dQ.homologyπ_eq_zero_iff hdQ
      (⟨mapRange (Int.castRingHom ℚ) xZ.val, LinearMap.mem_ker.mpr <| by
        rw [← hcomm xZ.val, LinearMap.mem_ker.mp xZ.2, map_zero]⟩ - yQ)).mp ?_
    rw [map_sub, hyQ_eq, sub_self]
  obtain ⟨zQ, hzQ⟩ := hdiff
  obtain ⟨yF, hyF⟩ := hfinQ yQ.val
  obtain ⟨zF, hzF⟩ := hfinQ zQ
  obtain ⟨k, yZF, zZF, hyZF, hzZF⟩ := exists_pnat_finsupp_int_lift yF zF
  let yZ : NovikovModule ℤ F := ofFinsupp F yZF
  let zZ : NovikovModule ℤ F := ofFinsupp F zZF
  have hyZ_map : mapRange (Int.castRingHom ℚ) yZ = (k : ℕ) • yQ.val := by
    change mapRange (Int.castRingHom ℚ) (ofFinsupp F yZF) = (k : ℕ) • yQ.val
    rw [mapRange_ofFinsupp, hyZF, map_nsmul, hyF]
  have hzZ_map : mapRange (Int.castRingHom ℚ) zZ = (k : ℕ) • zQ := by
    change mapRange (Int.castRingHom ℚ) (ofFinsupp F zZF) = (k : ℕ) • zQ
    rw [mapRange_ofFinsupp, hzZF, map_nsmul, hzF]
  have hinj : Injective (mapRange (F := F) (Int.castRingHom ℚ)) :=
    mapRange_injective (ρ := Int.castRingHom ℚ) Int.cast_injective
  have hyZ_ker : dZ yZ = 0 := hinj <| by
    rw [hcomm yZ, hyZ_map, map_nsmul, LinearMap.mem_ker.mp yQ.2, smul_zero, map_zero]
  have hrel : (k : ℕ) • xZ.val - yZ = dZ zZ := hinj <| by
    rw [map_sub, map_nsmul, hcomm zZ, hyZ_map, hzZ_map, ← smul_sub, map_nsmul, hzQ]
  refine ⟨k, ⟨yZ, LinearMap.mem_ker.mpr hyZ_ker⟩, ?_, ?_⟩
  · symm
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub, dZ.homologyπ_eq_zero_iff hdZ]
    exact ⟨zZ, hrel.symm⟩
  · have hk_ne : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    rw [← actionLevel_mapRange_eq_of_injective (ρ := Int.castRingHom ℚ) Int.cast_injective yZ,
      hyZ_map, ← Nat.cast_smul_eq_nsmul ℚ, actionLevel_smul_eq_of_nonZeroDivisor hk_ne]

/-- **Integral-to-rational stabilization:** when every rational chain is finitely supported (in
particular whenever `Finite S` or on any homogeneous piece of an `InjectiveGrading` monotone Floer
complex), $\inf_{k \in \mathbb{N}_+} \rho(d_{\mathbb{Z}}, F; k \cdot \alpha) =
\rho(d_{\mathbb{Q}}, F; \iota_* \alpha)$. -/
theorem iInf_pnat_smul_spectralInvariant_eq_rat {S : Type*} {F : S → ℝ}
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (hfinQ : ∀ w : NovikovModule ℚ F, w ∈ LinearMap.range (ofFinsupp F))
    (α : dZ.homology hdZ) :
    (⨅ k : ℕ+, spectralInvariant dZ hdZ ((k : ℕ) • α)) =
      spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α) := by
  refine le_antisymm ?_ (spectralInvariant_rat_le_iInf_pnat_smul hdZ hdQ hcomm α)
  rw [← EReal.le_of_forall_lt_iff_le]
  intro u hu
  obtain ⟨yQ, hyQ_eq, hyQ_lt⟩ := exists_homologyπ_eq_and_actionLevel_lt hu
  obtain ⟨k, yZ, hyZ_class, hyZ_lev⟩ :=
    exists_pnat_int_cycle_eq_actionLevel hdZ hdQ hcomm hfinQ hyQ_eq
  exact (iInf_le _ k).trans
    (((spectralInvariant_le_actionLevel_of_eq hyZ_class).trans_eq hyZ_lev).trans hyQ_lt.le)

/-- Specialization of `iInf_pnat_smul_spectralInvariant_eq_rat` to any finite generator set
`[Finite S]`. -/
theorem iInf_pnat_smul_spectralInvariant_eq_rat_of_finite {S : Type*} [Finite S] {F : S → ℝ}
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (α : dZ.homology hdZ) :
    (⨅ k : ℕ+, spectralInvariant dZ hdZ ((k : ℕ) • α)) =
      spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α) :=
  iInf_pnat_smul_spectralInvariant_eq_rat hdZ hdQ hcomm
    (fun _ ↦ mem_range_ofFinsupp_iff.mpr (Set.toFinite _)) α

/-- **Attainment of integral-to-rational stabilization:** when a rational cycle $y_{\mathbb{Q}}$
attains $\rho_{\mathbb{Q}}(\iota_* \alpha) = \ell_F(y_{\mathbb{Q}})$ and rational chains are
finitely supported, there exists $k \in \mathbb{N}_+$ with exact equality
$\rho_{\mathbb{Z}}(k \cdot \alpha) = \rho_{\mathbb{Q}}(\iota_* \alpha)$. -/
theorem exists_pnat_smul_spectralInvariant_eq_rat {S : Type*} {F : S → ℝ}
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (hfinQ : ∀ w : NovikovModule ℚ F, w ∈ LinearMap.range (ofFinsupp F))
    {α : dZ.homology hdZ} {yQ : LinearMap.ker dQ}
    (hyQ_eq : dQ.homologyπ hdQ yQ = homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α)
    (hyQ_lev_eq : actionLevel yQ.val =
      spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α)) :
    ∃ k : ℕ+, spectralInvariant dZ hdZ ((k : ℕ) • α) =
      spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α) := by
  obtain ⟨k, yZ, hyZ_class, hyZ_lev⟩ :=
    exists_pnat_int_cycle_eq_actionLevel hdZ hdQ hcomm hfinQ hyQ_eq
  refine ⟨k, le_antisymm ?_ ?_⟩
  · exact (spectralInvariant_le_actionLevel_of_eq hyZ_class).trans_eq (hyZ_lev.trans hyQ_lev_eq)
  · exact (spectralInvariant_rat_le_iInf_pnat_smul hdZ hdQ hcomm _).trans (iInf_le _ k)

/-- **Unconditional attainment of integral-to-rational stabilization on finite generator sets:**
when `Finite S`, the action levels of rational cycles representing $\iota_* \alpha$ take finitely
many values in $F(S) \cup \{\bot\}$, so some $k \in \mathbb{N}_+$ attains
$\rho_{\mathbb{Z}}(k \cdot \alpha) = \rho_{\mathbb{Q}}(\iota_* \alpha)$. -/
theorem exists_pnat_smul_spectralInvariant_eq_rat_of_finite {S : Type*} [Finite S] {F : S → ℝ}
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (α : dZ.homology hdZ) :
    ∃ k : ℕ+, spectralInvariant dZ hdZ ((k : ℕ) • α) =
      spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α) := by
  let αQ := homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcomm α
  let A : Set EReal := {l | ∃ z : LinearMap.ker dQ, dQ.homologyπ hdQ z = αQ ∧ l = actionLevel z.val}
  have hA_ne : A.Nonempty := by
    obtain ⟨z, hzeq⟩ := dQ.homologyπ_surjective hdQ αQ
    exact ⟨actionLevel z.val, z, hzeq, rfl⟩
  have hA_fin : A.Finite := by
    refine ((Set.finite_range fun s : S ↦ (F s : EReal)).insert ⊥).subset ?_
    rintro _ ⟨z, -, rfl⟩
    by_cases hz : z.val = 0
    · simp [hz]
    · obtain ⟨s, -, hs⟩ := exists_mem_support_actionLevel_eq hz
      exact Set.mem_insert_of_mem _ ⟨s, hs.symm⟩
  obtain ⟨_, ⟨yQ, hyQ_eq, rfl⟩, hyQ_min⟩ := Set.Finite.exists_minimalFor id A hA_fin hA_ne
  refine exists_pnat_smul_spectralInvariant_eq_rat hdZ hdQ hcomm
    (fun _ ↦ mem_range_ofFinsupp_iff.mpr (Set.toFinite _)) hyQ_eq ?_
  refine le_antisymm ?_ (spectralInvariant_le_actionLevel_of_eq hyQ_eq)
  rw [spectralInvariant_def]
  exact le_sInf fun l hl ↦ le_of_not_gt fun hlt ↦ hlt.not_ge (hyQ_min hl hlt.le)

end IntToRatStabilization

/-! ### Prime-characteristic reductions and non-divisible multiple bounds -/

section PrimeReductions

variable {S : Type*} {F : S → ℝ}

/-- **Prime-nondivisible multiple bound:** for a prime $p$ and any integer $k \in \mathbb{N}_+$ not
divisible by $p$, reducing modulo $p$ via `Int.castRingHom (ZMod p)` and inverting
$(k : \mathrm{ZMod}\,p)$ yields
$\rho_{\mathbb{Z}/p}(\overline{\alpha}) \le \inf_{p \nmid k} \rho_{\mathbb{Z}}(k \cdot \alpha)$. -/
theorem spectralInvariant_zmod_le_iInf_not_dvd (p : ℕ) [Fact p.Prime]
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dP : NovikovModule (ZMod p) F →ₗ[ZMod p] NovikovModule (ZMod p) F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdP : dP ∘ₗ dP = 0)
    (hcomm : ∀ a, mapRange (Int.castRingHom (ZMod p)) (dZ a) =
      dP (mapRange (Int.castRingHom (ZMod p)) a))
    (α : dZ.homology hdZ) :
    spectralInvariant dP hdP (homologyMapRange (Int.castRingHom (ZMod p)) hdZ hdP hcomm α) ≤
      ⨅ (k : ℕ+) (_ : ¬ p ∣ (k : ℕ)), spectralInvariant dZ hdZ ((k : ℕ) • α) := by
  refine le_iInf fun k ↦ le_iInf fun hk ↦ ?_
  have hk_ne : ((k : ℕ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [← EReal.le_of_forall_lt_iff_le]
  intro u hu
  obtain ⟨z, hzeq, hzlt⟩ := exists_homologyπ_eq_and_actionLevel_lt hu
  let yP : NovikovModule (ZMod p) F :=
    (((k : ℕ) : ZMod p)⁻¹) • mapRange (Int.castRingHom (ZMod p)) z.val
  have hyP_ker : dP yP = 0 := by
    simp only [yP, map_smul, ← hcomm z.val, LinearMap.mem_ker.mp z.2, map_zero, smul_zero]
  have hyP_class : dP.homologyπ hdP ⟨yP, LinearMap.mem_ker.mpr hyP_ker⟩ =
      homologyMapRange (Int.castRingHom (ZMod p)) hdZ hdP hcomm α := by
    have hmul : ((k : ℕ) : ZMod p) • dP.homologyπ hdP ⟨yP, LinearMap.mem_ker.mpr hyP_ker⟩ =
        ((k : ℕ) : ZMod p) • homologyMapRange (Int.castRingHom (ZMod p)) hdZ hdP hcomm α := by
      rw [← map_smul]
      have hsub : ((k : ℕ) : ZMod p) • (⟨yP, LinearMap.mem_ker.mpr hyP_ker⟩ : LinearMap.ker dP) =
          ⟨mapRange (Int.castRingHom (ZMod p)) z.val, LinearMap.mem_ker.mpr <| by
            rw [← hcomm z.val, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
        apply Subtype.ext
        change ((k : ℕ) : ZMod p) • yP = mapRange (Int.castRingHom (ZMod p)) z.val
        rw [smul_smul, mul_inv_cancel₀ hk_ne, one_smul]
      rw [hsub, ← homologyMapRange_homologyπ (Int.castRingHom (ZMod p)) hdZ hdP hcomm,
        hzeq, map_nsmul, Nat.cast_smul_eq_nsmul]
    have hinv := congrArg (fun v ↦ (((k : ℕ) : ZMod p)⁻¹) • v) hmul
    simpa only [smul_smul, inv_mul_cancel₀ hk_ne, one_smul] using hinv
  have hyP_lev : actionLevel yP ≤ actionLevel z.val :=
    (actionLevel_smul_le _ _).trans (actionLevel_mapRange_le _ _)
  exact ((spectralInvariant_le_actionLevel_of_eq hyP_class).trans hyP_lev).trans hzlt.le

/-- **Prime refinement dichotomy, part 1:** when $\rho_{\mathbb{Z}/p} <
\rho_{\mathbb{Q}} = \inf_{k \in \mathbb{N}_+} \rho_{\mathbb{Z}}(k \cdot \alpha)$, strict inequality
$\rho_{\mathbb{Z}/p} < \inf_{p \nmid k} \rho_{\mathbb{Z}}(k \cdot \alpha)$ holds automatically. -/
theorem lt_iInf_not_dvd_of_zmod_lt_rat {cP cQ : EReal} {f : ℕ+ → EReal} {p : ℕ}
    (hstab : (⨅ k : ℕ+, f k) = cQ) (hlt : cP < cQ) :
    cP < ⨅ (k : ℕ+) (_ : ¬ p ∣ (k : ℕ)), f k :=
  hlt.trans_le <| hstab ▸ le_iInf fun k ↦ le_iInf fun _ ↦ iInf_le f k

/-- **Prime refinement dichotomy, part 2:** when $\rho_{\mathbb{Q}} =
\inf_{k \in \mathbb{N}_+} \rho_{\mathbb{Z}}(k \cdot \alpha) < \rho_{\mathbb{Z}/p} \le
\inf_{p \nmid k} \rho_{\mathbb{Z}}(k \cdot \alpha)$, one has
$\inf_{k \in \mathbb{N}_+} \rho_{\mathbb{Z}}(k \cdot \alpha) <
\inf_{p \nmid k} \rho_{\mathbb{Z}}(k \cdot \alpha)$, so any minimizer must be divisible by $p$. -/
theorem iInf_pnat_lt_iInf_not_dvd_of_rat_lt_zmod {cP cQ : EReal} {f : ℕ+ → EReal} {p : ℕ}
    (hstab : (⨅ k : ℕ+, f k) = cQ)
    (hmod : cP ≤ ⨅ (k : ℕ+) (_ : ¬ p ∣ (k : ℕ)), f k) (hlt : cQ < cP) :
    (⨅ k : ℕ+, f k) < ⨅ (k : ℕ+) (_ : ¬ p ∣ (k : ℕ)), f k :=
  (hstab.trans_lt hlt).trans_le hmod

/-- Infimum over all primes $p$ satisfies $\inf_p \rho_{\mathbb{Z}/p}(\overline{\alpha}) \le
\inf_{k \in \mathbb{N}_+} \rho_{\mathbb{Z}}(k \cdot \alpha)$ because every $k \in \mathbb{N}_+$
admits a prime $p > k$ not dividing $k$. -/
theorem iInf_prime_spectralInvariant_zmod_le_iInf_pnat
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dP : ∀ p : ℕ, [Fact p.Prime] →
      NovikovModule (ZMod p) F →ₗ[ZMod p] NovikovModule (ZMod p) F}
    (hdZ : dZ ∘ₗ dZ = 0)
    (hdP : ∀ (p : ℕ) [Fact p.Prime], dP p ∘ₗ dP p = 0)
    (hcomm : ∀ (p : ℕ) [Fact p.Prime] (a : NovikovModule ℤ F),
      mapRange (Int.castRingHom (ZMod p)) (dZ a) =
        dP p (mapRange (Int.castRingHom (ZMod p)) a))
    (α : dZ.homology hdZ) :
    (⨅ (p : ℕ) (_ : Fact p.Prime),
      spectralInvariant (dP p) (hdP p)
        (homologyMapRange (Int.castRingHom (ZMod p)) hdZ (hdP p) (hcomm p) α)) ≤
      ⨅ k : ℕ+, spectralInvariant dZ hdZ ((k : ℕ) • α) := by
  refine le_iInf fun k ↦ ?_
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes ((k : ℕ) + 1)
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hnot_dvd : ¬ p ∣ (k : ℕ) :=
    Nat.not_dvd_of_pos_of_lt k.pos (Nat.lt_of_succ_le hp_gt)
  refine (iInf_le _ p).trans ((iInf_le _ hp_fact).trans ?_)
  exact (spectralInvariant_zmod_le_iInf_not_dvd p hdZ (hdP p) (hcomm p) α).trans
    ((iInf_le _ k).trans (iInf_le _ hnot_dvd))

/-- Infimum over all primes $p$ is bounded above by the rational spectral invariant when
rational chains are finitely supported. -/
theorem iInf_prime_spectralInvariant_zmod_le_rat
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dQ : NovikovModule ℚ F →ₗ[ℚ] NovikovModule ℚ F}
    {dP : ∀ p : ℕ, [Fact p.Prime] →
      NovikovModule (ZMod p) F →ₗ[ZMod p] NovikovModule (ZMod p) F}
    (hdZ : dZ ∘ₗ dZ = 0) (hdQ : dQ ∘ₗ dQ = 0)
    (hdP : ∀ (p : ℕ) [Fact p.Prime], dP p ∘ₗ dP p = 0)
    (hcommQ : ∀ a, mapRange (Int.castRingHom ℚ) (dZ a) = dQ (mapRange (Int.castRingHom ℚ) a))
    (hcommP : ∀ (p : ℕ) [Fact p.Prime] (a : NovikovModule ℤ F),
      mapRange (Int.castRingHom (ZMod p)) (dZ a) =
        dP p (mapRange (Int.castRingHom (ZMod p)) a))
    (hfinQ : ∀ w : NovikovModule ℚ F, w ∈ LinearMap.range (ofFinsupp F))
    (α : dZ.homology hdZ) :
    (⨅ (p : ℕ) (_ : Fact p.Prime),
      spectralInvariant (dP p) (hdP p)
        (homologyMapRange (Int.castRingHom (ZMod p)) hdZ (hdP p) (hcommP p) α)) ≤
      spectralInvariant dQ hdQ (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ hcommQ α) :=
  (iInf_prime_spectralInvariant_zmod_le_iInf_pnat hdZ hdP hcommP α).trans_eq
    (iInf_pnat_smul_spectralInvariant_eq_rat hdZ hdQ hcommQ hfinQ α)

/-- Supremum over all primes $p$ satisfies $\sup_p \rho_{\mathbb{Z}/p}(\overline{\alpha}) \le
\rho_{\mathbb{Z}}(\alpha)$. -/
theorem sSup_prime_spectralInvariant_zmod_le_int
    {dZ : NovikovModule ℤ F →ₗ[ℤ] NovikovModule ℤ F}
    {dP : ∀ p : ℕ, [Fact p.Prime] →
      NovikovModule (ZMod p) F →ₗ[ZMod p] NovikovModule (ZMod p) F}
    (hdZ : dZ ∘ₗ dZ = 0)
    (hdP : ∀ (p : ℕ) [Fact p.Prime], dP p ∘ₗ dP p = 0)
    (hcommP : ∀ (p : ℕ) [Fact p.Prime] (a : NovikovModule ℤ F),
      mapRange (Int.castRingHom (ZMod p)) (dZ a) =
        dP p (mapRange (Int.castRingHom (ZMod p)) a))
    (α : dZ.homology hdZ) :
    (⨆ (p : ℕ) (_ : Fact p.Prime),
      spectralInvariant (dP p) (hdP p)
        (homologyMapRange (Int.castRingHom (ZMod p)) hdZ (hdP p) (hcommP p) α)) ≤
      spectralInvariant dZ hdZ α :=
  iSup_le fun p ↦ iSup_le fun _ ↦
    spectralInvariant_homologyMapRange_le (Int.castRingHom (ZMod p)) hdZ (hdP p) (hcommP p) α

end PrimeReductions

/-! ### Torsion-gap counterexample separating $\rho_{\mathbb{Q}}$ and $\rho_{\mathbb{Z}}$ -/

section Witness

/-- Three-point potential $F(0) = 0, F(1) = 1, F(2) = 2$ on `Fin 3`. -/
def coeffGapPotential : Fin 3 → ℝ := ![0, 1, 2]

/-- Evaluation of `coeffGapPotential` at `0`. -/
@[simp]
theorem coeffGapPotential_zero : coeffGapPotential 0 = 0 := by rfl

/-- Evaluation of `coeffGapPotential` at `1`. -/
@[simp]
theorem coeffGapPotential_one : coeffGapPotential 1 = 1 := by rfl

/-- Evaluation of `coeffGapPotential` at `2`. -/
@[simp]
theorem coeffGapPotential_two : coeffGapPotential 2 = 2 := by rfl

/-- Integer kernel $m \colon \mathrm{Fin}\,3 \times \mathrm{Fin}\,3 \to R$ sending $e_2 \mapsto
2 e_1 - 2 e_0$ and $e_0, e_1 \mapsto 0$, witnessing a $2$-torsion spectral drop from level $1$ to
level $0$. -/
def coeffGapKernel (R : Type*) [Ring R] : Fin 3 → Fin 3 → R
  | 2, 1 => 2
  | 2, 0 => -2
  | _, _ => 0

private lemma coeffGapKernel_pot {R : Type*} [Ring R] :
    ∀ p₁ p₀ : Fin 3, coeffGapKernel R p₁ p₀ ≠ 0 →
      coeffGapPotential p₀ ≤ coeffGapPotential p₁ + 0 := by
  intro p₁ p₀ hne
  fin_cases p₁ <;> fin_cases p₀ <;>
    simp [coeffGapKernel, coeffGapPotential] at hne ⊢

private lemma coeffGapKernel_fin (R : Type*) [Ring R] (p₁ : Fin 3) :
    coeffGapKernel R p₁ ∈ NovikovModule R coeffGapPotential :=
  mem_iff.mpr fun _ ↦ Set.toFinite _

/-- The filtration-preserving differential $d_R \colon \mathrm{Nov}_R(F) \to \mathrm{Nov}_R(F)$
induced by `coeffGapKernel R`. -/
def coeffGapDifferential (R : Type*) [Ring R] :
    NovikovModule R coeffGapPotential →ₗ[R] NovikovModule R coeffGapPotential :=
  kernelMap coeffGapKernel_pot (coeffGapKernel_fin R)

/-- Coordinate evaluation of `coeffGapDifferential R`. -/
theorem coeffGapDifferential_eval {R : Type*} [Ring R] (x : NovikovModule R coeffGapPotential) :
    (coeffGapDifferential R x).val 0 = x.val 2 * (-2) ∧
      (coeffGapDifferential R x).val 1 = x.val 2 * 2 ∧
      (coeffGapDifferential R x).val 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coeffGapDifferential, kernelMap_apply_val, finsum_eq_sum_of_fintype,
      Fin.sum_univ_three, coeffGapKernel]

/-- `coeffGapDifferential R` is square-zero: $d_R \circ d_R = 0$. -/
theorem coeffGapDifferential_comp_self (R : Type*) [Ring R] :
    coeffGapDifferential R ∘ₗ coeffGapDifferential R = 0 := by
  ext a p₀
  have h1 := coeffGapDifferential_eval a
  have h2 := coeffGapDifferential_eval (coeffGapDifferential R a)
  fin_cases p₀
  · simp [h2.1, h1.2.2]
  · simp [h2.2.1, h1.2.2]
  · simp [h2.2.2]

/-- Coefficient change along any ring homomorphism $\rho \colon R \to+* R'$ intertwines
`coeffGapDifferential`. -/
theorem mapRange_coeffGapDifferential {R R' : Type*} [Ring R] [Ring R'] (ρ : R →+* R')
    (a : NovikovModule R coeffGapPotential) :
    mapRange ρ (coeffGapDifferential R a) = coeffGapDifferential R' (mapRange ρ a) := by
  have hρ_ker : ∀ p₁ p₀, ρ (coeffGapKernel R p₁ p₀) = coeffGapKernel R' p₁ p₀ := by
    intro p₁ p₀
    fin_cases p₁ <;> fin_cases p₀ <;> simp [coeffGapKernel, map_ofNat]
  calc
    mapRange ρ (coeffGapDifferential R a) =
        kernelMap (fun p₁ p₀ h ↦ coeffGapKernel_pot p₁ p₀ (by rwa [hρ_ker] at h))
          (fun p₁ ↦ by simpa [hρ_ker p₁] using coeffGapKernel_fin R' p₁) (mapRange ρ a) :=
      mapRange_kernelMap ρ coeffGapKernel_pot (coeffGapKernel_fin R) _ _ a
    _ = coeffGapDifferential R' (mapRange ρ a) := by
      ext p₀
      simp [coeffGapDifferential, kernelMap_apply_val, hρ_ker]

/-- **Explicit torsion-gap counterexample:** for $\alpha = [e_1] \in H(d_{\mathbb{Z}})$,
$\rho_{\mathbb{Z}}(\alpha) = 1$, $\rho_{\mathbb{Z}}(2 \cdot \alpha) = 0$,
$\rho_{\mathbb{Q}}(\iota_* \alpha) = 0$, and $\rho_{\mathbb{Z}/2}(\overline{\alpha}) = 1$,
strictly separating integral and rational spectral invariants on a non-torsion class. -/
theorem spectralInvariant_rat_lt_int_coeffGap :
    let hdZ := coeffGapDifferential_comp_self ℤ
    let hdQ := coeffGapDifferential_comp_self ℚ
    let hd2 := coeffGapDifferential_comp_self (ZMod 2)
    let e1Z : LinearMap.ker (coeffGapDifferential ℤ) :=
      ⟨single 1 1, LinearMap.mem_ker.mpr <| by
        ext p₀; have hev := coeffGapDifferential_eval (single 1 (1 : ℤ))
        fin_cases p₀ <;> simp [hev.1, hev.2.1, hev.2.2]⟩
    let α := (coeffGapDifferential ℤ).homologyπ hdZ e1Z
    spectralInvariant (coeffGapDifferential ℤ) hdZ α = 1 ∧
      spectralInvariant (coeffGapDifferential ℤ) hdZ ((2 : ℕ) • α) = 0 ∧
      spectralInvariant (coeffGapDifferential ℚ) hdQ
        (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ
          (mapRange_coeffGapDifferential (Int.castRingHom ℚ)) α) = 0 ∧
      spectralInvariant (coeffGapDifferential (ZMod 2)) hd2
        (homologyMapRange (Int.castRingHom (ZMod 2)) hdZ hd2
          (mapRange_coeffGapDifferential (Int.castRingHom (ZMod 2))) α) = 1 := by
  intro hdZ hdQ hd2 e1Z α
  have hpot_nn {R : Type} [Ring R] {x : NovikovModule R coeffGapPotential} (hx : x ≠ 0) :
      (0 : EReal) ≤ actionLevel x := by
    obtain ⟨s, -, hs⟩ := exists_mem_support_actionLevel_eq hx
    rw [hs]; fin_cases s <;> simp [coeffGapPotential]
  have hcZ1 : spectralInvariant (coeffGapDifferential ℤ) hdZ α = 1 := by
    refine le_antisymm ((spectralInvariant_le_actionLevel hdZ e1Z).trans_eq (by simp [e1Z])) ?_
    rw [spectralInvariant_def, le_sInf_iff]
    rintro _ ⟨z, hz_eq, rfl⟩
    obtain ⟨w, hw⟩ : (z.val - e1Z.val) ∈ LinearMap.range (coeffGapDifferential ℤ) :=
      ((coeffGapDifferential ℤ).homologyπ_eq_zero_iff hdZ (z - e1Z)).mp
        (by rw [map_sub, hz_eq, sub_self])
    have hw1 : (coeffGapDifferential ℤ w).val 1 = z.val.val 1 - 1 := by
      simpa [e1Z, single_val] using
        congrArg (fun u : NovikovModule ℤ coeffGapPotential ↦ u.val 1) hw
    rw [(coeffGapDifferential_eval w).2.1] at hw1
    exact (le_actionLevel_of_ne_zero (by omega : z.val.val 1 ≠ 0)).trans_eq' (by simp)
  let e0_2Z : LinearMap.ker (coeffGapDifferential ℤ) :=
    ⟨single 0 2, LinearMap.mem_ker.mpr <| by
      ext p₀; have hev := coeffGapDifferential_eval (single 0 (2 : ℤ))
      fin_cases p₀ <;> simp [hev.1, hev.2.1, hev.2.2]⟩
  have h2α_eq : (coeffGapDifferential ℤ).homologyπ hdZ e0_2Z = (2 : ℕ) • α := by
    symm
    rw [← map_nsmul, ← sub_eq_zero, ← map_sub, (coeffGapDifferential ℤ).homologyπ_eq_zero_iff hdZ]
    refine ⟨single 2 1, ?_⟩
    ext p₀; have hev := coeffGapDifferential_eval (single 2 (1 : ℤ))
    fin_cases p₀ <;> simp [hev.1, hev.2.1, hev.2.2, e1Z, e0_2Z]
  have hcZ2 : spectralInvariant (coeffGapDifferential ℤ) hdZ ((2 : ℕ) • α) = 0 := by
    refine le_antisymm
      ((spectralInvariant_le_actionLevel_of_eq h2α_eq).trans_eq (by simp [e0_2Z])) ?_
    rw [spectralInvariant_def, le_sInf_iff]
    rintro _ ⟨z, hz_eq, rfl⟩
    by_cases hz0 : z.val = 0
    · exfalso
      obtain ⟨w, hw⟩ : (z - e0_2Z : LinearMap.ker (coeffGapDifferential ℤ)).val ∈
          LinearMap.range (coeffGapDifferential ℤ) :=
        ((coeffGapDifferential ℤ).homologyπ_eq_zero_iff hdZ (z - e0_2Z)).mp
          (by rw [map_sub, hz_eq, h2α_eq, sub_self])
      have hw0 : (coeffGapDifferential ℤ w).val 0 = -2 := by
        simpa [e0_2Z, single_val, hz0] using
          congrArg (fun u : NovikovModule ℤ coeffGapPotential ↦ u.val 0) hw
      have hw1 : (coeffGapDifferential ℤ w).val 1 = 0 := by
        simpa [e0_2Z, single_val, hz0] using
          congrArg (fun u : NovikovModule ℤ coeffGapPotential ↦ u.val 1) hw
      rw [(coeffGapDifferential_eval w).1] at hw0
      rw [(coeffGapDifferential_eval w).2.1] at hw1
      omega
    · exact hpot_nn (R := ℤ) hz0
  have hcQ : spectralInvariant (coeffGapDifferential ℚ) hdQ
      (homologyMapRange (Int.castRingHom ℚ) hdZ hdQ
        (mapRange_coeffGapDifferential (Int.castRingHom ℚ)) α) = 0 := by
    refine le_antisymm ?_ ?_
    · exact (spectralInvariant_rat_le_iInf_pnat_smul hdZ hdQ
        (mapRange_coeffGapDifferential (Int.castRingHom ℚ)) α).trans
        ((iInf_le (fun k : ℕ+ ↦ spectralInvariant (coeffGapDifferential ℤ) hdZ ((k : ℕ) • α))
          ⟨2, by decide⟩).trans_eq hcZ2)
    · rw [spectralInvariant_def, le_sInf_iff]
      rintro _ ⟨z, hz_eq, rfl⟩
      by_cases hz0 : z.val = 0
      · exfalso
        let e1Q : LinearMap.ker (coeffGapDifferential ℚ) :=
          ⟨mapRange (Int.castRingHom ℚ) e1Z.val, LinearMap.mem_ker.mpr <| by
            rw [← mapRange_coeffGapDifferential, LinearMap.mem_ker.mp e1Z.2, map_zero]⟩
        obtain ⟨w, hw⟩ : (z - e1Q : LinearMap.ker (coeffGapDifferential ℚ)).val ∈
            LinearMap.range (coeffGapDifferential ℚ) :=
          ((coeffGapDifferential ℚ).homologyπ_eq_zero_iff hdQ (z - e1Q)).mp
            (by rw [map_sub, hz_eq]; simp [α, e1Q])
        have hw0 : (coeffGapDifferential ℚ w).val 0 = 0 := by
          simpa [e1Q, e1Z, single_val, hz0] using
            congrArg (fun u : NovikovModule ℚ coeffGapPotential ↦ u.val 0) hw
        have hw1 : (coeffGapDifferential ℚ w).val 1 = -1 := by
          simpa [e1Q, e1Z, single_val, hz0] using
            congrArg (fun u : NovikovModule ℚ coeffGapPotential ↦ u.val 1) hw
        rw [(coeffGapDifferential_eval w).1] at hw0
        rw [(coeffGapDifferential_eval w).2.1] at hw1
        linarith
      · exact hpot_nn (R := ℚ) hz0
  have hc2 : spectralInvariant (coeffGapDifferential (ZMod 2)) hd2
      (homologyMapRange (Int.castRingHom (ZMod 2)) hdZ hd2
        (mapRange_coeffGapDifferential (Int.castRingHom (ZMod 2))) α) = 1 := by
    refine le_antisymm ((spectralInvariant_homologyMapRange_le (Int.castRingHom (ZMod 2)) hdZ hd2
      (mapRange_coeffGapDifferential (Int.castRingHom (ZMod 2))) α).trans_eq hcZ1) ?_
    rw [spectralInvariant_def, le_sInf_iff]
    rintro _ ⟨z, hz_eq, rfl⟩
    let e1_2 : LinearMap.ker (coeffGapDifferential (ZMod 2)) :=
      ⟨mapRange (Int.castRingHom (ZMod 2)) e1Z.val, LinearMap.mem_ker.mpr <| by
        rw [← mapRange_coeffGapDifferential, LinearMap.mem_ker.mp e1Z.2, map_zero]⟩
    obtain ⟨w, hw⟩ : (z - e1_2 : LinearMap.ker (coeffGapDifferential (ZMod 2))).val ∈
        LinearMap.range (coeffGapDifferential (ZMod 2)) :=
      ((coeffGapDifferential (ZMod 2)).homologyπ_eq_zero_iff hd2 (z - e1_2)).mp
        (by rw [map_sub, hz_eq]; simp [α, e1_2])
    have hw1 : (coeffGapDifferential (ZMod 2) w).val 1 = z.val.val 1 - 1 := by
      simpa [e1_2, e1Z, single_val] using
        congrArg (fun u : NovikovModule (ZMod 2) coeffGapPotential ↦ u.val 1) hw
    rw [(coeffGapDifferential_eval w).2.1, show (2 : ZMod 2) = 0 by decide, mul_zero] at hw1
    have hz1 : z.val.val 1 = 1 := sub_eq_zero.mp hw1.symm
    exact (le_actionLevel_of_ne_zero (hz1 ▸ one_ne_zero)).trans_eq' (by simp)
  exact ⟨hcZ1, hcZ2, hcQ, hc2⟩

end Witness

end TauCeti.NovikovModule
