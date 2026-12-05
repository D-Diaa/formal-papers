module

public import PaperLib.Topology.Compactification.StoneCechChar
public import PaperLib.Topology.Connected.Continuum

import Mathlib.Topology.UrysohnsLemma

/-!
# Stone--Čech Compactifications of Topological Sums and Non-standard Intervals

This module develops the theory of Stone--Čech compactifications of disjoint topological sums
$\bigoplus_{i \in I} K_i$ (`Σ i : I, K i`) and non-standard unit intervals $\mathbb{I}_U$
($U \in \mathrm{Ultrafilter}\ I$), on canonical `Mathlib` and `PaperLib` carriers:

1. **Topological sums and their Stone--Čech fibers (Hart Cor. 2.2)**:
   - Separation and local compactness of `Σ i : I, K i` (`normalSpace_sigma`, `t4Space_sigma`,
     `locallyCompactSpace_sigma`), the canonical subsum `sigmaSubsum`, and the Stone--Čech
     projection `sigmaBetaProj : StoneCech (Σ i : I, K i) → Ultrafilter I` extending
     `sigmaPureFst : (Σ i : I, K i) → Ultrafilter I`.
   - Exact description of fibers `sigmaFibre K U := sigmaBetaProj K ⁻¹' {U}` as ultrafilter set
     limits $\bigcap_{J \in U} \overline{\bigcup_{i \in J} K_i}$, ultralimit points
     `sigmaUltralimit x U` as the unique point of $K_U \cap \overline{\{x_i \mid i \in I\}}$,
     and remainder preservation for compact summands.
   - Connectedness and continuum structure of fibers (`isContinuum_sigmaFibre`,
     `connectedComponent_eq_sigmaFibre`), ultralimit equality (`sigmaUltralimit_eq_iff`),
     unconditional cut-point sufficiency for continua (`isCutPoint_sigmaUltralimit_of_mem`),
     punctured connectedness via dense continuum-wise connected subsets
     (`isConnected_sigmaFibre_diff_of_dense_continuumConnected`), and the full cut-point
     characterization for locally connected continua
     (`isCutPoint_sigmaUltralimit_iff_of_locallyConnected`).
2. **Non-standard intervals $\mathbb{I}_U$, Hart Prop. 2.6, Hart Cor. 2.4, and Hart Lem. 2.3**:
   - The disjoint sum `intervalSum I := Σ _ : I, unitInterval`, non-standard interval
     `intervalFibre U` ($\mathbb{I}_U$), endpoints `intervalZero U` ($0_U$), `intervalOne U`
     ($1_U$), midpoint `intervalHalf U` ($(1/2)_U$), punctured interval `openIntervalFibre U`
     ($\check{\mathbb{I}}_U$), standard points `standardPoints U` ($P_U$), and interior standard
     points `standardInteriorPoints U` ($P_U \setminus \{0_U, 1_U\}$).
   - **Density of interior standard points (Hart Prop. 2.6)**
     (`closure_standardInteriorPoints_eq_intervalFibre`), **subband continua and punctured
     connectedness** (`subbandContinuum`, `isConnected_of_openIntervalFibre_subset`,
     `isConnected_openIntervalFibre`), and **cut-points of $\mathbb{I}_U$ (Hart Lem. 2.3)**
     (`isCutPoint_intervalUltralimit_iff`).

## Main declarations

- `TopologicalSpace.sigmaPureFst`, `TopologicalSpace.sigmaSubsum`,
  `TopologicalSpace.normalSpace_sigma`, `TopologicalSpace.t4Space_sigma`,
  `TopologicalSpace.locallyCompactSpace_sigma`, `TopologicalSpace.sigmaBetaProj`,
  `TopologicalSpace.closure_image_sigmaSubsum_eq_preimage`, `TopologicalSpace.sigmaFibre`,
  `TopologicalSpace.sigmaFibre_eq_iInter_closure`, `TopologicalSpace.sigmaUltralimit`,
  `TopologicalSpace.sigmaFibre_inter_closure_range_eq_singleton`,
  `TopologicalSpace.sigmaFibre_pure_eq_image`,
  `TopologicalSpace.not_isPrincipal_sigmaBetaProj_of_notMem_range`,
  `TopologicalSpace.isContinuum_sigmaFibre`, `TopologicalSpace.connectedComponent_eq_sigmaFibre`,
  `TopologicalSpace.sigmaUltralimit_eq_iff`, `TopologicalSpace.isCutPoint_sigmaUltralimit_of_mem`,
  `TopologicalSpace.isConnected_sigmaFibre_diff_of_dense_continuumConnected`,
  `TopologicalSpace.not_isCutPoint_sigmaUltralimit_of_dense_continuumConnected`,
  `TopologicalSpace.isCutPoint_sigmaUltralimit_iff_of_locallyConnected`:
  topological sums, Stone--Čech fibers, ultralimits, connected components, and general cut-points.
- `TopologicalSpace.intervalSum`, `TopologicalSpace.intervalBetaProj`,
  `TopologicalSpace.intervalFibre`, `TopologicalSpace.isContinuum_intervalFibre`,
  `TopologicalSpace.intervalUltralimit`, `TopologicalSpace.intervalZero`,
  `TopologicalSpace.intervalOne`, `TopologicalSpace.intervalHalf`,
  `TopologicalSpace.openIntervalFibre`, `TopologicalSpace.standardPoints`,
  `TopologicalSpace.standardInteriorPoints`,
  `TopologicalSpace.closure_standardInteriorPoints_eq_intervalFibre`,
  `TopologicalSpace.subbandContinuum`, `TopologicalSpace.isConnected_of_openIntervalFibre_subset`,
  `TopologicalSpace.isConnected_openIntervalFibre`,
  `TopologicalSpace.isConnected_intervalFibre_diff_zero`,
  `TopologicalSpace.isConnected_intervalFibre_diff_one`,
  `TopologicalSpace.not_isCutPoint_intervalZero`, `TopologicalSpace.not_isCutPoint_intervalOne`,
  `TopologicalSpace.isCutPoint_intervalUltralimit_of_forall_mem_Ioo`,
  `TopologicalSpace.isCutPoint_intervalUltralimit_iff_mem_Ioo`,
  `TopologicalSpace.isCutPoint_intervalUltralimit_iff`:
  non-standard intervals, density, punctured connectedness, and cut-point characterization.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Function Set Topology

universe u v

/-! ### 1. Topological sums, separation, local compactness, and Stone--Čech fibers -/

section TopologicalSum

variable {I : Type u} (K : I → Type v)

/-- The canonical projection from a topological sum $\bigoplus_{i \in I} K_i$ into the
ultrafilter compactification $\beta I = \mathrm{Ultrafilter}\ I$, sending $\langle i, x \rangle$
to `pure i`. -/
def sigmaPureFst : (Σ i : I, K i) → Ultrafilter I := fun p ↦ pure p.1

theorem sigmaPureFst_def (p : Σ i : I, K i) : sigmaPureFst K p = pure p.1 := rfl

@[simp, grind =]
theorem sigmaPureFst_apply (i : I) (x : K i) : sigmaPureFst K ⟨i, x⟩ = pure i := rfl

/-- The subsum $\bigcup_{i \in J} K_i \subseteq \bigoplus_{i \in I} K_i$ over a subset
$J \subseteq I$. -/
def sigmaSubsum (J : Set I) : Set (Σ i : I, K i) := {p | p.1 ∈ J}

theorem sigmaSubsum_def (J : Set I) : sigmaSubsum K J = {p | p.1 ∈ J} := rfl

@[simp, grind =]
theorem mem_sigmaSubsum_iff {J : Set I} {p : Σ i : I, K i} :
    p ∈ sigmaSubsum K J ↔ p.1 ∈ J := Iff.rfl

@[simp] theorem sigmaSubsum_compl (J : Set I) : sigmaSubsum K Jᶜ = (sigmaSubsum K J)ᶜ := rfl

@[simp] theorem sigmaSubsum_univ : sigmaSubsum K (Set.univ : Set I) = Set.univ := rfl

@[simp] theorem sigmaSubsum_empty : sigmaSubsum K (∅ : Set I) = ∅ := rfl

@[simp] theorem sigmaSubsum_inter (J₁ J₂ : Set I) :
    sigmaSubsum K (J₁ ∩ J₂) = sigmaSubsum K J₁ ∩ sigmaSubsum K J₂ := rfl

@[simp] theorem sigmaSubsum_union (J₁ J₂ : Set I) :
    sigmaSubsum K (J₁ ∪ J₂) = sigmaSubsum K J₁ ∪ sigmaSubsum K J₂ := rfl

@[simp]
theorem sigmaSubsum_singleton (i : I) :
    sigmaSubsum K ({i} : Set I) = Set.range (Sigma.mk i : K i → Σ j, K j) := by
  ext ⟨j, x⟩
  simp only [mem_sigmaSubsum_iff, Set.mem_singleton_iff, Set.mem_range]
  exact ⟨fun h ↦ h ▸ ⟨x, rfl⟩, fun ⟨_, hy⟩ ↦ (Sigma.mk.inj_iff.mp hy).1.symm⟩

variable [∀ i, TopologicalSpace (K i)]

/-- The projection `sigmaPureFst K` is continuous on $\bigoplus_{i \in I} K_i$. -/
@[continuity, fun_prop]
theorem continuous_sigmaPureFst : Continuous (sigmaPureFst K) :=
  continuous_sigma_iff.mpr fun i ↦ by
    change Continuous fun _ : K i ↦ (pure i : Ultrafilter I)
    exact continuous_const

/-- Every subsum `sigmaSubsum K J` is clopen in $\bigoplus_{i \in I} K_i$. -/
theorem isClopen_sigmaSubsum (J : Set I) : IsClopen (sigmaSubsum K J) :=
  ⟨isOpen_compl_iff.mp (by rw [← sigmaSubsum_compl]; exact isOpen_sigma_fst_preimage Jᶜ),
    isOpen_sigma_fst_preimage J⟩

/-- A topological sum of normal spaces is normal. -/
theorem normalSpace_sigma [∀ i, NormalSpace (K i)] : NormalSpace (Σ i : I, K i) where
  normal s t hs ht hdisj := by
    have hsep : ∀ i : I, ∃ u v : Set (K i), IsOpen u ∧ IsOpen v ∧
        Sigma.mk i ⁻¹' s ⊆ u ∧ Sigma.mk i ⁻¹' t ⊆ v ∧ Disjoint u v := fun i ↦
      normal_separation (isClosed_sigma_iff.mp hs i) (isClosed_sigma_iff.mp ht i)
        (hdisj.preimage (Sigma.mk i))
    choose u v hu hv hsu htv huv using hsep
    refine ⟨⋃ i, Sigma.mk i '' u i, ⋃ i, Sigma.mk i '' v i,
      isOpen_iUnion fun i ↦ isOpenMap_sigmaMk _ (hu i),
      isOpen_iUnion fun i ↦ isOpenMap_sigmaMk _ (hv i),
      fun ⟨i, x⟩ hx ↦ Set.mem_iUnion.mpr ⟨i, x, hsu i hx, rfl⟩,
      fun ⟨i, x⟩ hx ↦ Set.mem_iUnion.mpr ⟨i, x, htv i hx, rfl⟩, ?_⟩
    rw [Set.disjoint_iUnion_left]
    intro i; rw [Set.disjoint_iUnion_right]; intro j; rw [Set.disjoint_iff]
    rintro _ ⟨⟨x, hxu, rfl⟩, ⟨y, hyv, hyx⟩⟩
    obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.mp hyx
    exact Set.disjoint_left.mp (huv j) hxu ((eq_of_heq hxy) ▸ hyv)

/-- A topological sum of $T_1$ spaces is $T_1$. -/
theorem t1Space_sigma [∀ i, T1Space (K i)] : T1Space (Σ i : I, K i) where
  t1 := fun ⟨i, x⟩ ↦ by
    rw [← Set.image_singleton (f := Sigma.mk i)]
    exact isClosedMap_sigmaMk _ isClosed_singleton

/-- A topological sum of $T_4$ spaces is $T_4$. -/
theorem t4Space_sigma [∀ i, T4Space (K i)] : T4Space (Σ i : I, K i) :=
  have := t1Space_sigma K; have := normalSpace_sigma K; ⟨⟩

/-- A topological sum of locally compact spaces is locally compact. -/
theorem locallyCompactSpace_sigma [∀ i, LocallyCompactSpace (K i)] :
    LocallyCompactSpace (Σ i : I, K i) where
  local_compact_nhds := fun ⟨i, x⟩ s hs ↦ by
    rw [Sigma.nhds_mk, Filter.mem_map] at hs
    obtain ⟨t, ht_nhds, ht_sub, ht_comp⟩ := local_compact_nhds hs
    exact ⟨Sigma.mk i '' t, Sigma.nhds_mk i x ▸ Filter.image_mem_map ht_nhds,
      Set.image_subset_iff.mpr ht_sub, ht_comp.image continuous_sigmaMk⟩

/-- The Stone--Čech extension $\beta\pi : \beta\bigl(\bigoplus_{i \in I} K_i\bigr) \to
\mathrm{Ultrafilter}\ I$ of `sigmaPureFst K`. -/
noncomputable def sigmaBetaProj : StoneCech (Σ i : I, K i) → Ultrafilter I :=
  stoneCechExtend (continuous_sigmaPureFst K)

theorem sigmaBetaProj_def : sigmaBetaProj K = stoneCechExtend (continuous_sigmaPureFst K) := rfl

@[continuity, fun_prop]
theorem continuous_sigmaBetaProj : Continuous (sigmaBetaProj K) :=
  continuous_stoneCechExtend (continuous_sigmaPureFst K)

@[simp, grind =]
theorem sigmaBetaProj_stoneCechUnit (p : Σ i : I, K i) :
    sigmaBetaProj K (stoneCechUnit p) = pure p.1 :=
  stoneCechExtend_stoneCechUnit (continuous_sigmaPureFst K) p

/-- For any subset $J \subseteq I$, the closure of $\eta(\bigcup_{i \in J} K_i)$ in
`StoneCech (Σ i, K i)` equals the preimage under `sigmaBetaProj K` of the basic clopen
$\{U \in \mathrm{Ultrafilter}\ I \mid J \in U\}$. -/
theorem closure_image_sigmaSubsum_eq_preimage (J : Set I) :
    closure (stoneCechUnit '' sigmaSubsum K J) =
      sigmaBetaProj K ⁻¹' {U : Ultrafilter I | J ∈ U} := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  have hfst : Continuous (Sigma.fst : (Σ i : I, K i) → I) :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_const
  exact (stoneCechExtend_pure_preimage_basic_eq_closure hfst J).symm

/-- The fiber $K_U := (\beta\pi)^{-1}(\{U\}) \subseteq \beta\bigl(\bigoplus_{i \in I} K_i\bigr)$
over an ultrafilter $U \in \mathrm{Ultrafilter}\ I$. -/
noncomputable def sigmaFibre (U : Ultrafilter I) : Set (StoneCech (Σ i : I, K i)) :=
  sigmaBetaProj K ⁻¹' {U}

theorem sigmaFibre_def (U : Ultrafilter I) : sigmaFibre K U = sigmaBetaProj K ⁻¹' {U} := rfl

@[simp, grind =]
theorem mem_sigmaFibre_iff {U : Ultrafilter I} {z : StoneCech (Σ i : I, K i)} :
    z ∈ sigmaFibre K U ↔ sigmaBetaProj K z = U := Iff.rfl

theorem isClosed_sigmaFibre (U : Ultrafilter I) : IsClosed (sigmaFibre K U) :=
  isClosed_singleton.preimage (continuous_sigmaBetaProj K)

theorem isCompact_sigmaFibre (U : Ultrafilter I) : IsCompact (sigmaFibre K U) :=
  (isClosed_sigmaFibre K U).isCompact

/-- **Fibre description for topological sums**: for any ultrafilter $U \in \mathrm{Ultrafilter}\ I$,
$K_U = \bigcap_{J \in U} \overline{\eta(\bigcup_{i \in J} K_i)}$. -/
theorem sigmaFibre_eq_iInter_closure (U : Ultrafilter I) :
    sigmaFibre K U = ⋂ J ∈ U, closure (stoneCechUnit '' sigmaSubsum K J) := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  have hfst : Continuous (Sigma.fst : (Σ i : I, K i) → I) :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_const
  have hfib := stoneCechExtend_pure_preimage_singleton_eq_ultrafilterSetLim hfst U
  change sigmaFibre K U = ultrafilterSetLim (fun i : I ↦ stoneCechUnit '' (Sigma.fst ⁻¹' {i})) U
    at hfib
  rw [hfib, ultrafilterSetLim_def]
  refine Set.iInter₂_congr fun J _ ↦ congrArg closure ?_
  ext z
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
    mem_sigmaSubsum_iff]
  exact ⟨fun ⟨i, hiJ, p, hp, hpz⟩ ↦ ⟨p, hp ▸ hiJ, hpz⟩,
    fun ⟨p, hpJ, hpz⟩ ↦ ⟨p.1, hpJ, p, rfl, hpz⟩⟩

/-- Compactness lemma: if a closed set `F` meets `closure (stoneCechUnit '' sigmaSubsum K J)` for
every `J ∈ U`, then `F` meets `sigmaFibre K U`. -/
private theorem nonempty_sigmaFibre_inter_of_forall_mem {U : Ultrafilter I}
    {F : Set (StoneCech (Σ i : I, K i))} (hF : IsClosed F)
    (hne : ∀ J ∈ U, (closure (stoneCechUnit '' sigmaSubsum K J) ∩ F).Nonempty) :
    (sigmaFibre K U ∩ F).Nonempty := by
  have _ : Nonempty {J : Set I // J ∈ U} := ⟨⟨Set.univ, U.univ_mem⟩⟩
  have hdir : Directed (· ⊇ ·)
      (fun J : {J : Set I // J ∈ U} ↦ closure (stoneCechUnit '' sigmaSubsum K J.1) ∩ F) := by
    intro ⟨J₁, hJ₁⟩ ⟨J₂, hJ₂⟩
    refine ⟨⟨J₁ ∩ J₂, U.inter_mem hJ₁ hJ₂⟩,
      Set.inter_subset_inter_left _ (closure_mono (Set.image_mono
        (by rw [sigmaSubsum_inter]; exact Set.inter_subset_left))),
      Set.inter_subset_inter_left _ (closure_mono (Set.image_mono
        (by rw [sigmaSubsum_inter]; exact Set.inter_subset_right)))⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
    (fun J ↦ hne J.1 J.2)
    (fun _ ↦ (isClosed_closure.inter hF).isCompact)
    (fun _ ↦ isClosed_closure.inter hF)
  refine ⟨z, ?_, (Set.mem_iInter.mp hz ⟨Set.univ, U.univ_mem⟩).2⟩
  rw [sigmaFibre_eq_iInter_closure]
  exact Set.mem_iInter₂.mpr fun J hJ ↦ (Set.mem_iInter.mp hz ⟨J, hJ⟩).1

/-- The ultrafilter limit point $x_U \in \beta\bigl(\bigoplus_{i \in I} K_i\bigr)$ of a choice
family $x : \forall i, K_i$ along an ultrafilter $U \in \mathrm{Ultrafilter}\ I$. -/
noncomputable def sigmaUltralimit (x : ∀ i : I, K i) (U : Ultrafilter I) :
    StoneCech (Σ i : I, K i) :=
  ultrafilterPointLim (fun i ↦ stoneCechUnit (⟨i, x i⟩ : Σ j, K j)) U

theorem sigmaUltralimit_def (x : ∀ i : I, K i) (U : Ultrafilter I) :
    sigmaUltralimit K x U =
      ultrafilterPointLim (fun i ↦ stoneCechUnit (⟨i, x i⟩ : Σ j, K j)) U := rfl

@[simp, grind =]
theorem sigmaUltralimit_pure (x : ∀ i : I, K i) (i : I) :
    sigmaUltralimit K x (pure i) = stoneCechUnit ⟨i, x i⟩ :=
  ultrafilterPointLim_pure _ i

/-- `sigmaBetaProj K` maps `sigmaUltralimit K x U` to `U`. -/
@[simp, grind =]
theorem sigmaBetaProj_sigmaUltralimit (x : ∀ i : I, K i) (U : Ultrafilter I) :
    sigmaBetaProj K (sigmaUltralimit K x U) = U := by
  have hcomp : sigmaBetaProj K ∘ ultrafilterPointLim (fun i ↦ stoneCechUnit (⟨i, x i⟩ : Σ j, K j)) =
      id := by
    refine Continuous.ext_on denseRange_pure
      ((continuous_sigmaBetaProj K).comp (continuous_ultrafilterPointLim _)) continuous_id ?_
    rintro _ ⟨i, rfl⟩
    simp
  exact congrFun hcomp U

/-- For every section $x : \forall i, K_i$ and ultrafilter $U$, `sigmaUltralimit K x U` belongs to
the fiber `sigmaFibre K U`. -/
theorem sigmaUltralimit_mem_sigmaFibre (x : ∀ i : I, K i) (U : Ultrafilter I) :
    sigmaUltralimit K x U ∈ sigmaFibre K U :=
  sigmaBetaProj_sigmaUltralimit K x U

/-- `sigmaUltralimit K x U` lies in the closure of the range
$\{ \eta(\langle i, x_i \rangle) \mid i \in I \}$. -/
theorem sigmaUltralimit_mem_closure_range (x : ∀ i : I, K i) (U : Ultrafilter I) :
    sigmaUltralimit K x U ∈
      closure (Set.range fun i : I ↦ (stoneCechUnit ⟨i, x i⟩ : StoneCech (Σ j, K j))) :=
  ultrafilterPointLim_mem_closure _ U

/-- For every `J ∈ U`, `sigmaUltralimit K x U` lies in the closure of
`{stoneCechUnit ⟨i, x i⟩ | i ∈ J}`. -/
private theorem sigmaUltralimit_mem_closure_image (x : ∀ i : I, K i) {U : Ultrafilter I}
    {J : Set I} (hJ : J ∈ U) :
    sigmaUltralimit K x U ∈
      closure ((fun i : I ↦ (stoneCechUnit ⟨i, x i⟩ : StoneCech (Σ j, K j))) '' J) := by
  have hmem : sigmaUltralimit K x U ∈ ({sigmaUltralimit K x U} : Set _) := Set.mem_singleton _
  rw [sigmaUltralimit_def, singleton_ultrafilterPointLim_eq_biInter_closure] at hmem
  exact Set.mem_iInter₂.mp hmem J hJ

/-- If two choice families $x, y : \forall i, K_i$ agree on a set in $U$, then they have the same
ultralimit `sigmaUltralimit K x U = sigmaUltralimit K y U`. -/
theorem sigmaUltralimit_congr {x y : ∀ i : I, K i} {U : Ultrafilter I}
    (hxy : {i : I | x i = y i} ∈ U) :
    sigmaUltralimit K x U = sigmaUltralimit K y U := by
  have hmem : sigmaUltralimit K x U ∈
      ({sigmaUltralimit K y U} : Set (StoneCech (Σ j, K j))) := by
    rw [sigmaUltralimit_def, singleton_ultrafilterPointLim_eq_biInter_closure]
    refine Set.mem_iInter₂.mpr fun J hJ ↦
      closure_mono ?_ (sigmaUltralimit_mem_closure_image K x (U.inter_mem hJ hxy))
    rintro _ ⟨i, ⟨hiJ, hixy⟩, rfl⟩
    exact ⟨i, hiJ, by dsimp only; rw [hixy]⟩
  exact Set.mem_singleton_iff.mp hmem

/-- **Uniqueness of the ultralimit point**: for any section $x : \forall i, K_i$ and ultrafilter
$U$, the intersection of $K_U$ with $\overline{\{\eta(\langle i, x_i \rangle) \mid i \in I\}}$ is
the singleton $\{x_U\}$. -/
theorem sigmaFibre_inter_closure_range_eq_singleton (x : ∀ i : I, K i) (U : Ultrafilter I) :
    sigmaFibre K U ∩
        closure (Set.range fun i : I ↦ (stoneCechUnit ⟨i, x i⟩ : StoneCech (Σ j, K j))) =
      {sigmaUltralimit K x U} := by
  refine Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr
      ⟨sigmaUltralimit_mem_sigmaFibre K x U, sigmaUltralimit_mem_closure_range K x U⟩)
  intro z ⟨hzF, hzR⟩
  rw [sigmaUltralimit_def, singleton_ultrafilterPointLim_eq_biInter_closure]
  refine Set.mem_iInter₂.mpr fun J hJ ↦ ?_
  rw [mem_closure_iff]
  intro W hW hzW
  let B : Set (StoneCech (Σ j, K j)) := sigmaBetaProj K ⁻¹' {V : Ultrafilter I | J ∈ V}
  have hzB : z ∈ B := by
    change J ∈ sigmaBetaProj K z
    rwa [(mem_sigmaFibre_iff K).mp hzF]
  obtain ⟨_, ⟨hwW, hwB⟩, ⟨i, rfl⟩⟩ := mem_closure_iff.mp hzR (W ∩ B)
    (hW.inter ((ultrafilter_isOpen_basic J).preimage (continuous_sigmaBetaProj K))) ⟨hzW, hzB⟩
  have hiJ : i ∈ J := by
    change J ∈ sigmaBetaProj K (stoneCechUnit ⟨i, x i⟩) at hwB
    simpa only [sigmaBetaProj_stoneCechUnit, Ultrafilter.mem_pure] using hwB
  exact ⟨stoneCechUnit ⟨i, x i⟩, hwW, ⟨i, hiJ, rfl⟩⟩

/-- When $K_i$ is compact, the fiber of `sigmaBetaProj K` over the principal ultrafilter `pure i`
is precisely the embedded summand $\eta(K_i)$. -/
theorem sigmaFibre_pure_eq_image {i : I} [CompactSpace (K i)] :
    sigmaFibre K (pure i) =
      stoneCechUnit '' Set.range (Sigma.mk i : K i → Σ j, K j) := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  have hfst : Continuous (Sigma.fst : (Σ i : I, K i) → I) :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_const
  have hpre : (Sigma.fst : (Σ j : I, K j) → I) ⁻¹' {i} =
      Set.range (Sigma.mk i : K i → Σ j, K j) := sigmaSubsum_singleton K i
  have hcomp : IsCompact ((Sigma.fst : (Σ j : I, K j) → I) ⁻¹' {i}) := by
    rw [hpre, ← Set.image_univ]
    exact isCompact_univ.image continuous_sigmaMk
  have hfib := stoneCechExtend_pure_preimage_pure_of_isCompact_fiber hfst hcomp
  rwa [hpre] at hfib

/-- **Remainder preservation for sums of compact spaces (Engelking Thm. 3.7.16)**: if every summand
$K_i$ is compact, then `sigmaBetaProj K` maps the Stone--Čech remainder
`(Set.range stoneCechUnit)ᶜ` into the ultrafilter remainder `(Set.range pure)ᶜ`. -/
theorem not_isPrincipal_sigmaBetaProj_of_notMem_range [∀ i, CompactSpace (K i)]
    {z : StoneCech (Σ i : I, K i)}
    (hz : z ∉ Set.range (stoneCechUnit : (Σ i : I, K i) → StoneCech (Σ i : I, K i))) :
    sigmaBetaProj K z ∉ Set.range (pure : I → Ultrafilter I) := by
  let _ : TopologicalSpace I := ⊥
  have _ : DiscreteTopology I := ⟨rfl⟩
  have hfst : Continuous (Sigma.fst : (Σ i : I, K i) → I) :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_const
  have hcomp : ∀ i : I, IsCompact ((Sigma.fst : (Σ j : I, K j) → I) ⁻¹' {i}) := fun i ↦ by
    have hpre : (Sigma.fst : (Σ j : I, K j) → I) ⁻¹' {i} =
        Set.range (Sigma.mk i : K i → Σ j, K j) := sigmaSubsum_singleton K i
    rw [hpre, ← Set.image_univ]
    exact isCompact_univ.image continuous_sigmaMk
  exact stoneCechExtend_pure_notMem_range_pure_of_isCompact_fiber hfst hcomp hz

/-- **Connectedness and continuum structure of Stone--Čech sum fibers**: if every
summand $K_i$ is connected (and therefore nonempty), then for every ultrafilter
$U \in \mathrm{Ultrafilter}\ I$, the fiber `sigmaFibre K U` is a continuum in
`StoneCech (Σ i : I, K i)`. -/
theorem isContinuum_sigmaFibre [∀ i, ConnectedSpace (K i)] (U : Ultrafilter I) :
    IsContinuum (sigmaFibre K U) := by
  have hne : (sigmaFibre K U).Nonempty :=
    ⟨sigmaUltralimit K (fun i ↦ Classical.arbitrary (K i)) U,
      sigmaUltralimit_mem_sigmaFibre K _ U⟩
  refine ⟨hne, isCompact_sigmaFibre K U, hne, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hsub hdisj
  have hAB_disj : Disjoint (sigmaFibre K U ∩ A) (sigmaFibre K U ∩ B) := by
    rw [Set.disjoint_iff]
    rintro z ⟨⟨hzF, hzA⟩, ⟨_, hzB⟩⟩
    exact Set.notMem_empty z (hdisj ▸ ⟨hzF, hzA, hzB⟩)
  have _ : NormalSpace (StoneCech (Σ i : I, K i)) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨U₁, U₂, hU₁, hU₂, hAU₁, hBU₂, hUdisj⟩ :=
    normal_separation ((isClosed_sigmaFibre K U).inter hA)
      ((isClosed_sigmaFibre K U).inter hB) hAB_disj
  have hF_sub : sigmaFibre K U ⊆ U₁ ∪ U₂ := fun z hz ↦
    (hsub hz).imp (fun hzA ↦ hAU₁ ⟨hz, hzA⟩) (fun hzB ↦ hBU₂ ⟨hz, hzB⟩)
  have hcov : ∃ J ∈ U, closure (stoneCechUnit '' sigmaSubsum K J) ⊆ U₁ ∪ U₂ := by
    by_contra hno
    push Not at hno
    obtain ⟨z, hzF, hznot⟩ := nonempty_sigmaFibre_inter_of_forall_mem K
      (hU₁.union hU₂).isClosed_compl (fun J hJ ↦ Set.not_subset.mp (hno J hJ))
    exact hznot (hF_sub hzF)
  obtain ⟨J, hJ, hJsub⟩ := hcov
  let J₁ : Set I := {i ∈ J | ∀ x : K i, stoneCechUnit (⟨i, x⟩ : Σ j, K j) ∈ U₁}
  let J₂ : Set I := {i ∈ J | ∀ x : K i, stoneCechUnit (⟨i, x⟩ : Σ j, K j) ∈ U₂}
  have hJ_eq : J = J₁ ∪ J₂ := by
    refine Subset.antisymm (fun i hiJ ↦ ?_) (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
    have himg_conn : IsPreconnected
        ((fun x : K i ↦ (stoneCechUnit ⟨i, x⟩ : StoneCech (Σ j, K j))) '' Set.univ) :=
      isPreconnected_univ.image _ (continuous_stoneCechUnit.comp continuous_sigmaMk).continuousOn
    have himg_sub : (fun x : K i ↦ (stoneCechUnit ⟨i, x⟩ : StoneCech (Σ j, K j))) '' Set.univ ⊆
        U₁ ∪ U₂ := by
      rintro _ ⟨x, -, rfl⟩
      exact hJsub (subset_closure ⟨⟨i, x⟩, hiJ, rfl⟩)
    have himg_disj :
        ((fun x : K i ↦ (stoneCechUnit ⟨i, x⟩ : StoneCech (Σ j, K j))) '' Set.univ) ∩ (U₁ ∩ U₂) =
          ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hUdisj, Set.inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint.mp himg_conn U₁ U₂ hU₁ hU₂ himg_sub himg_disj
      with h1 | h2
    · exact Or.inl ⟨hiJ, fun x ↦ h1 ⟨x, Set.mem_univ x, rfl⟩⟩
    · exact Or.inr ⟨hiJ, fun x ↦ h2 ⟨x, Set.mem_univ x, rfl⟩⟩
  rw [hJ_eq] at hJ
  rcases Ultrafilter.union_mem_iff.mp hJ with hJ₁ | hJ₂
  · left
    intro z hzF
    have hzcl : z ∈ closure (stoneCechUnit '' sigmaSubsum K J₁) := by
      rw [sigmaFibre_eq_iInter_closure] at hzF
      exact Set.mem_iInter₂.mp hzF J₁ hJ₁
    have hnotU₂ : z ∉ U₂ := fun hzU₂ ↦ by
      obtain ⟨_, ⟨hwU₂, ⟨⟨i, x⟩, hiJ₁, rfl⟩⟩⟩ := mem_closure_iff.mp hzcl U₂ hU₂ hzU₂
      exact Set.disjoint_left.mp hUdisj (hiJ₁.2 x) hwU₂
    exact (hsub hzF).resolve_right fun hzB ↦ hnotU₂ (hBU₂ ⟨hzF, hzB⟩)
  · right
    intro z hzF
    have hzcl : z ∈ closure (stoneCechUnit '' sigmaSubsum K J₂) := by
      rw [sigmaFibre_eq_iInter_closure] at hzF
      exact Set.mem_iInter₂.mp hzF J₂ hJ₂
    have hnotU₁ : z ∉ U₁ := fun hzU₁ ↦ by
      obtain ⟨_, ⟨hwU₁, ⟨⟨i, x⟩, hiJ₂, rfl⟩⟩⟩ := mem_closure_iff.mp hzcl U₁ hU₁ hzU₁
      exact Set.disjoint_left.mp hUdisj hwU₁ (hiJ₂.2 x)
    exact (hsub hzF).resolve_left fun hzA ↦ hnotU₁ (hAU₁ ⟨hzF, hzA⟩)

/-- **Characterization of connected components of Stone--Čech sums**: if every summand
$K_i$ is connected, then the connected component of any point $z \in \beta(\bigoplus_{i \in I} K_i)$
is precisely the fiber `sigmaFibre K (sigmaBetaProj K z)`. -/
theorem connectedComponent_eq_sigmaFibre [∀ i, ConnectedSpace (K i)]
    (z : StoneCech (Σ i : I, K i)) :
    connectedComponent z = sigmaFibre K (sigmaBetaProj K z) := by
  refine Subset.antisymm (fun w hw ↦ ?_)
    ((isContinuum_sigmaFibre K (sigmaBetaProj K z)).isPreconnected.subset_connectedComponent
      ((mem_sigmaFibre_iff K).mpr rfl))
  have himg : sigmaBetaProj K '' connectedComponent z = {sigmaBetaProj K z} :=
    (continuous_sigmaBetaProj K).image_connectedComponent_eq_singleton z
  exact Set.mem_singleton_iff.mp (himg ▸ Set.mem_image_of_mem _ hw)

/-- Closedness of the partial graph `{(i, x i) | i ∈ J}` in `Σ i : I, K i`. -/
private theorem isClosed_sigmaPartialSection [∀ i, T1Space (K i)]
    (x : ∀ i : I, K i) (J : Set I) :
    IsClosed ((fun i : I ↦ (⟨i, x i⟩ : Σ j, K j)) '' J) :=
  isClosed_sigma_iff.mpr fun i ↦ by
    by_cases hi : i ∈ J
    · have hpre : Sigma.mk i ⁻¹' ((fun j : I ↦ (⟨j, x j⟩ : Σ k, K k)) '' J) = {x i} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ let ⟨rfl, ht⟩ := Sigma.mk.inj_iff.mp h; (eq_of_heq ht).symm,
          fun h ↦ h ▸ ⟨i, hi, rfl⟩⟩
      rw [hpre]; exact isClosed_singleton
    · have hpre : Sigma.mk i ⁻¹' ((fun j : I ↦ (⟨j, x j⟩ : Σ k, K k)) '' J) = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, hj, h⟩
        exact hi ((Sigma.mk.inj_iff.mp h).1 ▸ hj)
      rw [hpre]; exact isClosed_empty

/-- Two ultralimit points `sigmaUltralimit K x U` and `sigmaUltralimit K y U` are equal if and
only if $\{i \in I \mid x_i = y_i\} \in U$. -/
theorem sigmaUltralimit_eq_iff [∀ i, NormalSpace (K i)] [∀ i, T1Space (K i)]
    {x y : ∀ i : I, K i} {U : Ultrafilter I} :
    sigmaUltralimit K x U = sigmaUltralimit K y U ↔ {i : I | x i = y i} ∈ U := by
  refine ⟨fun hEq ↦ ?_, sigmaUltralimit_congr K⟩
  by_contra hnot
  let J : Set I := {i : I | x i ≠ y i}
  have hne : J ∈ U := by
    simpa only [J, Set.compl_ofPred, not_not] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
  have hZdisj : Disjoint ((fun i : I ↦ (⟨i, x i⟩ : Σ j, K j)) '' J)
      ((fun i : I ↦ (⟨i, y i⟩ : Σ j, K j)) '' J) := by
    rw [Set.disjoint_iff]
    rintro ⟨i, t⟩ ⟨⟨j₁, hj₁, h₁⟩, ⟨j₂, _, h₂⟩⟩
    obtain ⟨rfl, htx⟩ := Sigma.mk.inj_iff.mp h₁
    obtain ⟨rfl, hty⟩ := Sigma.mk.inj_iff.mp h₂
    exact hj₁ ((eq_of_heq htx).trans (eq_of_heq hty).symm)
  have _ : NormalSpace (Σ i : I, K i) := normalSpace_sigma K
  have hdisj := disjoint_closure_stoneCechUnit_image_of_disjoint
    (isClosed_sigmaPartialSection K x J) (isClosed_sigmaPartialSection K y J) hZdisj
  have hmem_cl : ∀ (w : ∀ i : I, K i), sigmaUltralimit K w U ∈
      closure (stoneCechUnit '' ((fun i : I ↦ (⟨i, w i⟩ : Σ j, K j)) '' J)) := fun w ↦ by
    have himg : (fun i : I ↦ (stoneCechUnit ⟨i, w i⟩ : StoneCech (Σ j, K j))) '' J =
        stoneCechUnit '' ((fun i : I ↦ (⟨i, w i⟩ : Σ j, K j)) '' J) := by
      rw [← Set.image_comp]; rfl
    rw [← himg]
    exact sigmaUltralimit_mem_closure_image K w hne
  exact Set.disjoint_left.mp hdisj (hmem_cl x) (hEq ▸ hmem_cl y)

/-- **Cut-point sufficiency for arbitrary topological sums of normal $T_1$ connected spaces
(including all continua)**: if $\{i \in I \mid x_i \text{ is a cut-point of } K_i\} \in U$, then
$x_U$ is a cut-point of the Stone--Čech fiber $K_U$. -/
theorem isCutPoint_sigmaUltralimit_of_mem [∀ i, NormalSpace (K i)] [∀ i, T1Space (K i)]
    [∀ i, ConnectedSpace (K i)] {x : ∀ i : I, K i} {U : Ultrafilter I}
    (hcut : {i : I | Set.IsCutPoint (Set.univ : Set (K i)) (x i)} ∈ U) :
    Set.IsCutPoint (sigmaFibre K U) (sigmaUltralimit K x U) := by
  classical
  let J : Set I := {i : I | Set.IsCutPoint (Set.univ : Set (K i)) (x i)}
  have hsep : ∀ i ∈ J, ∃ (A B : Set (K i)), IsOpen A ∧ IsOpen B ∧
      ((Set.univ : Set (K i)) \ {x i}) ⊆ A ∪ B ∧
      ((Set.univ : Set (K i)) \ {x i}) ∩ (A ∩ B) = ∅ ∧
      (∃ a ∈ (Set.univ : Set (K i)) \ {x i}, a ∉ B) ∧
      (∃ b ∈ (Set.univ : Set (K i)) \ {x i}, b ∉ A) := fun i hi ↦ by
    have hnotpre : ¬ IsPreconnected ((Set.univ : Set (K i)) \ {x i}) := hi.2.2
    rw [isPreconnected_iff_subset_of_disjoint] at hnotpre
    push Not at hnotpre
    obtain ⟨A, B, hA, hB, hsub, hdisj, hnotA, hnotB⟩ := hnotpre
    exact ⟨A, B, hA, hB, hsub, hdisj, Set.not_subset.mp hnotB, Set.not_subset.mp hnotA⟩
  let A : ∀ i : I, Set (K i) := fun i ↦ if h : i ∈ J then (hsep i h).choose else ∅
  let B : ∀ i : I, Set (K i) := fun i ↦ if h : i ∈ J then (hsep i h).choose_spec.choose else ∅
  have hAB : ∀ (i : I) (h : i ∈ J), IsOpen (A i) ∧ IsOpen (B i) ∧
      ((Set.univ : Set (K i)) \ {x i}) ⊆ A i ∪ B i ∧
      ((Set.univ : Set (K i)) \ {x i}) ∩ (A i ∩ B i) = ∅ ∧
      (∃ a ∈ (Set.univ : Set (K i)) \ {x i}, a ∉ B i) ∧
      (∃ b ∈ (Set.univ : Set (K i)) \ {x i}, b ∉ A i) := fun i h ↦ by
    simpa only [A, B, h, ↓reduceDIte] using (hsep i h).choose_spec.choose_spec
  let L : Set (Σ i : I, K i) := {p | p.1 ∈ J ∧ p.2 ∉ B p.1 \ {x p.1}}
  let R : Set (Σ i : I, K i) := {p | p.1 ∈ J ∧ p.2 ∉ A p.1 \ {x p.1}}
  have hL_closed : IsClosed L := isClosed_sigma_iff.mpr fun i ↦ by
    by_cases hi : i ∈ J
    · have hpre : Sigma.mk i ⁻¹' L = (B i \ {x i})ᶜ := by
        ext t; simp [L, hi]
      rw [hpre]
      exact ((hAB i hi).2.1.sdiff isClosed_singleton).isClosed_compl
    · have hpre : Sigma.mk i ⁻¹' L = ∅ := by ext t; simp [L, hi]
      rw [hpre]; exact isClosed_empty
  have hR_closed : IsClosed R := isClosed_sigma_iff.mpr fun i ↦ by
    by_cases hi : i ∈ J
    · have hpre : Sigma.mk i ⁻¹' R = (A i \ {x i})ᶜ := by
        ext t; simp [R, hi]
      rw [hpre]
      exact ((hAB i hi).1.sdiff isClosed_singleton).isClosed_compl
    · have hpre : Sigma.mk i ⁻¹' R = ∅ := by ext t; simp [R, hi]
      rw [hpre]; exact isClosed_empty
  have hLR_union : L ∪ R = sigmaSubsum K J := by
    ext ⟨i, t⟩
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_sigmaSubsum_iff, L, R]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have htB : t ∈ B i \ {x i} := hnot.1 hi
    have htA : t ∈ A i \ {x i} := hnot.2 hi
    exact Set.notMem_empty t ((hAB i hi).2.2.2.1 ▸
      ⟨⟨Set.mem_univ t, htA.2⟩, htA.1, htB.1⟩)
  have hLR_inter : L ∩ R = (fun i : I ↦ (⟨i, x i⟩ : Σ j, K j)) '' J := by
    ext ⟨i, t⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, L, R]
    constructor
    · rintro ⟨⟨hi, htL⟩, ⟨_, htR⟩⟩
      have htx : t = x i := by
        by_contra hne
        rcases (hAB i hi).2.2.1 ⟨Set.mem_univ t, hne⟩ with htA | htB
        · exact htR ⟨htA, hne⟩
        · exact htL ⟨htB, hne⟩
      exact ⟨i, hi, Sigma.ext rfl (heq_of_eq htx.symm)⟩
    · rintro ⟨j, hj, h⟩
      obtain ⟨rfl, ht⟩ := Sigma.mk.inj_iff.mp h
      have htx : t = x j := (eq_of_heq ht).symm
      subst htx
      exact ⟨⟨hj, fun hB ↦ hB.2 rfl⟩, ⟨hj, fun hA ↦ hA.2 rfl⟩⟩
  have _ : NormalSpace (Σ i : I, K i) := normalSpace_sigma K
  have hcl_inter : closure (stoneCechUnit '' L) ∩ closure (stoneCechUnit '' R) ⊆
      closure (Set.range fun i : I ↦ (stoneCechUnit ⟨i, x i⟩ : StoneCech (Σ j, K j))) := by
    rw [← closure_stoneCechUnit_image_inter_eq hL_closed hR_closed, hLR_inter]
    refine closure_mono ?_
    rintro _ ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  have hF_sub : sigmaFibre K U ⊆
      closure (stoneCechUnit '' L) ∪ closure (stoneCechUnit '' R) := by
    rw [← closure_union, ← Set.image_union, hLR_union]
    intro z hzF
    rw [sigmaFibre_eq_iInter_closure] at hzF
    exact Set.mem_iInter₂.mp hzF J hcut
  have heq_of_inter : ∀ {z : StoneCech (Σ i : I, K i)}, z ∈ sigmaFibre K U →
      z ∈ closure (stoneCechUnit '' L) → z ∈ closure (stoneCechUnit '' R) →
      z = sigmaUltralimit K x U := fun {z} hzF hzL hzR ↦ by
    have hz_sing : z ∈ ({sigmaUltralimit K x U} : Set (StoneCech (Σ i : I, K i))) := by
      rw [← sigmaFibre_inter_closure_range_eq_singleton K x U]
      exact ⟨hzF, hcl_inter ⟨hzL, hzR⟩⟩
    exact Set.mem_singleton_iff.mp hz_sing
  let a : ∀ i : I, K i := fun i ↦
    if h : i ∈ J then (hAB i h).2.2.2.2.1.choose else x i
  let b : ∀ i : I, K i := fun i ↦
    if h : i ∈ J then (hAB i h).2.2.2.2.2.choose else x i
  have ha_spec : ∀ (i : I) (h : i ∈ J), a i ≠ x i ∧ a i ∉ B i := fun i h ↦ by
    have hsp := (hAB i h).2.2.2.2.1.choose_spec
    simpa only [a, h, ↓reduceDIte] using ⟨hsp.1.2, hsp.2⟩
  have hb_spec : ∀ (i : I) (h : i ∈ J), b i ≠ x i ∧ b i ∉ A i := fun i h ↦ by
    have hsp := (hAB i h).2.2.2.2.2.choose_spec
    simpa only [b, h, ↓reduceDIte] using ⟨hsp.1.2, hsp.2⟩
  have ha_ne : sigmaUltralimit K a U ≠ sigmaUltralimit K x U := fun hEq ↦ by
    obtain ⟨i, hiJ, hia⟩ := U.nonempty_of_mem (U.inter_mem hcut ((sigmaUltralimit_eq_iff K).mp hEq))
    exact (ha_spec i hiJ).1 hia
  have hb_ne : sigmaUltralimit K b U ≠ sigmaUltralimit K x U := fun hEq ↦ by
    obtain ⟨i, hiJ, hib⟩ := U.nonempty_of_mem (U.inter_mem hcut ((sigmaUltralimit_eq_iff K).mp hEq))
    exact (hb_spec i hiJ).1 hib
  have ha_memL : sigmaUltralimit K a U ∈ closure (stoneCechUnit '' L) :=
    closure_mono (by
      rintro _ ⟨i, hiJ, rfl⟩
      exact ⟨⟨i, a i⟩, ⟨hiJ, fun hB ↦ (ha_spec i hiJ).2 hB.1⟩, rfl⟩)
      (sigmaUltralimit_mem_closure_image K a hcut)
  have hb_memR : sigmaUltralimit K b U ∈ closure (stoneCechUnit '' R) :=
    closure_mono (by
      rintro _ ⟨i, hiJ, rfl⟩
      exact ⟨⟨i, b i⟩, ⟨hiJ, fun hA ↦ (hb_spec i hiJ).2 hA.1⟩, rfl⟩)
      (sigmaUltralimit_mem_closure_image K b hcut)
  refine ⟨sigmaUltralimit_mem_sigmaFibre K x U, (isContinuum_sigmaFibre K U).isConnected, ?_⟩
  intro hpre
  have hdisj : (sigmaFibre K U \ {sigmaUltralimit K x U}) ∩
      (closure (stoneCechUnit '' L) ∩ closure (stoneCechUnit '' R)) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun ⟨hzF, hzne⟩ hzL hzR ↦ hzne (heq_of_inter hzF hzL hzR)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre
      (closure (stoneCechUnit '' L)) (closure (stoneCechUnit '' R))
      isClosed_closure isClosed_closure (Set.sdiff_subset.trans hF_sub) hdisj with hsubL | hsubR
  · exact hb_ne (heq_of_inter (sigmaUltralimit_mem_sigmaFibre K b U)
      (hsubL ⟨sigmaUltralimit_mem_sigmaFibre K b U, hb_ne⟩) hb_memR)
  · exact ha_ne (heq_of_inter (sigmaUltralimit_mem_sigmaFibre K a U)
      ha_memL (hsubR ⟨sigmaUltralimit_mem_sigmaFibre K a U, ha_ne⟩))

/-- **Punctured fiber connectedness via dense continuum-wise connected subsets**: for any family of
continua `K i`, if for `U`-many indices `i` the punctured space `K i \ {x i}` contains a dense
subset `D_i` of `K i` any two of whose points lie in a subcontinuum of `K i \ {x i}`, then
`sigmaFibre K U \ {sigmaUltralimit K x U}` is connected. -/
theorem isConnected_sigmaFibre_diff_of_dense_continuumConnected
    [∀ i, CompactSpace (K i)] [∀ i, ConnectedSpace (K i)] [∀ i, T2Space (K i)]
    {x : ∀ i : I, K i} {U : Ultrafilter I}
    (hD : {i : I | ∃ D : Set (K i), Dense D ∧ x i ∉ D ∧
      ∀ a ∈ D, ∀ b ∈ D, ∃ C : Set (K i), IsContinuum C ∧ a ∈ C ∧ b ∈ C ∧ x i ∉ C} ∈ U) :
    IsConnected (sigmaFibre K U \ {sigmaUltralimit K x U}) := by
  classical
  let J : Set I := {i : I | ∃ D : Set (K i), Dense D ∧ x i ∉ D ∧
    ∀ a ∈ D, ∀ b ∈ D, ∃ C : Set (K i), IsContinuum C ∧ a ∈ C ∧ b ∈ C ∧ x i ∉ C}
  let D : ∀ i : I, Set (K i) := fun i ↦ if h : i ∈ J then h.choose else ∅
  have hD_spec : ∀ (i : I) (h : i ∈ J), Dense (D i) ∧ x i ∉ D i ∧
      ∀ a ∈ D i, ∀ b ∈ D i, ∃ C : Set (K i), IsContinuum C ∧ a ∈ C ∧ b ∈ C ∧ x i ∉ C :=
    fun i h ↦ by simpa only [D, h, ↓reduceDIte] using h.choose_spec
  have hp_ex : ∀ (i : I) (h : i ∈ J), (D i).Nonempty := fun i h ↦ (hD_spec i h).1.nonempty
  let p : ∀ i : I, K i := fun i ↦ if h : i ∈ J then (hp_ex i h).choose else x i
  have hp_mem : ∀ (i : I) (h : i ∈ J), p i ∈ D i := fun i h ↦ by
    simpa only [p, h, ↓reduceDIte] using (hp_ex i h).choose_spec
  let Sec := {y : ∀ i : I, K i // ∀ i ∈ J, y i ∈ D i}
  let Cfam : Sec → ∀ i : I, Set (K i) := fun y i ↦
    if h : i ∈ J then
      ((hD_spec i h).2.2 (p i) (hp_mem i h) (y.1 i) (y.2 i h)).choose
    else Set.univ
  have hCfam_spec : ∀ (y : Sec) (i : I) (h : i ∈ J),
      IsContinuum (Cfam y i) ∧ p i ∈ Cfam y i ∧ y.1 i ∈ Cfam y i ∧ x i ∉ Cfam y i :=
    fun y i h ↦ by
      simpa only [Cfam, h, ↓reduceDIte] using
        ((hD_spec i h).2.2 (p i) (hp_mem i h) (y.1 i) (y.2 i h)).choose_spec
  let band : Sec → Set (StoneCech (Σ i : I, K i)) := fun y ↦
    let L : I → Type v := fun i ↦ Cfam y i
    let incl : (Σ i : I, L i) → Σ i : I, K i := fun q ↦ ⟨q.1, q.2.1⟩
    have hincl : Continuous incl :=
      continuous_sigma_iff.mpr fun _ ↦ continuous_sigmaMk.comp continuous_subtype_val
    stoneCechExtend (continuous_stoneCechUnit.comp hincl) '' sigmaFibre L U
  have hband_prop : ∀ y : Sec, IsContinuum (band y) ∧
      sigmaUltralimit K p U ∈ band y ∧ sigmaUltralimit K y.1 U ∈ band y ∧
      band y ⊆ sigmaFibre K U \ {sigmaUltralimit K x U} := fun y ↦ by
    let L : I → Type v := fun i ↦ Cfam y i
    have _ : ∀ i, ConnectedSpace (L i) := fun i ↦ by
      by_cases h : i ∈ J
      · exact Subtype.connectedSpace (hCfam_spec y i h).1.isConnected
      · have hC : Cfam y i = Set.univ := by simp [Cfam, h]
        exact Subtype.connectedSpace (hC ▸ isConnected_univ)
    let incl : (Σ i : I, L i) → Σ i : I, K i := fun q ↦ ⟨q.1, q.2.1⟩
    have hincl : Continuous incl :=
      continuous_sigma_iff.mpr fun _ ↦ continuous_sigmaMk.comp continuous_subtype_val
    let Φ : StoneCech (Σ i : I, L i) → StoneCech (Σ i : I, K i) :=
      stoneCechExtend (continuous_stoneCechUnit.comp hincl)
    have hΦ_cont : Continuous Φ := continuous_stoneCechExtend _
    have hproj_eq : sigmaBetaProj K ∘ Φ = sigmaBetaProj L :=
      Continuous.ext_on denseRange_stoneCechUnit
        ((continuous_sigmaBetaProj K).comp hΦ_cont) (continuous_sigmaBetaProj L)
        (by rintro _ ⟨q, rfl⟩; simp [Φ, incl])
    have hΦ_ulim : ∀ (w : ∀ i : I, K i) (hw : ∀ i, w i ∈ Cfam y i),
        Φ (sigmaUltralimit L (fun i ↦ ⟨w i, hw i⟩) U) = sigmaUltralimit K w U := fun w hw ↦
      congrFun (Continuous.ext_on denseRange_pure
        (hΦ_cont.comp (continuous_ultrafilterPointLim _)) (continuous_ultrafilterPointLim _)
        (by rintro _ ⟨i, rfl⟩; simp [Φ, incl])) U
    have hp_C : ∀ i, p i ∈ Cfam y i := fun i ↦ by
      by_cases h : i ∈ J; exacts [(hCfam_spec y i h).2.1, by simp [Cfam, h]]
    have hy_C : ∀ i, y.1 i ∈ Cfam y i := fun i ↦ by
      by_cases h : i ∈ J; exacts [(hCfam_spec y i h).2.2.1, by simp [Cfam, h]]
    refine ⟨(isContinuum_sigmaFibre L U).image hΦ_cont.continuousOn,
      ⟨sigmaUltralimit L (fun i ↦ ⟨p i, hp_C i⟩) U,
        sigmaUltralimit_mem_sigmaFibre L _ U, hΦ_ulim p hp_C⟩,
      ⟨sigmaUltralimit L (fun i ↦ ⟨y.1 i, hy_C i⟩) U,
        sigmaUltralimit_mem_sigmaFibre L _ U, hΦ_ulim y.1 hy_C⟩, ?_⟩
    rintro _ ⟨w, hwF, rfl⟩
    refine ⟨(congrFun hproj_eq w).trans hwF, fun hEq ↦ ?_⟩
    let Z : Set (Σ i : I, K i) := {q | q.1 ∈ J ∧ q.2 ∈ Cfam y q.1}
    have hZ_closed : IsClosed Z := isClosed_sigma_iff.mpr fun i ↦ by
      by_cases hi : i ∈ J
      · have hpre : Sigma.mk i ⁻¹' Z = Cfam y i := by ext t; simp [Z, hi]
        rw [hpre]; exact (hCfam_spec y i hi).1.isCompact.isClosed
      · have hpre : Sigma.mk i ⁻¹' Z = ∅ := by ext t; simp [Z, hi]
        rw [hpre]; exact isClosed_empty
    have hZX_disj : Disjoint Z ((fun i : I ↦ (⟨i, x i⟩ : Σ j, K j)) '' J) := by
      rw [Set.disjoint_iff]
      rintro ⟨i, t⟩ ⟨⟨hi, htC⟩, ⟨j, _, hj⟩⟩
      obtain ⟨rfl, htx⟩ := Sigma.mk.inj_iff.mp hj
      exact (hCfam_spec y j hi).2.2.2 ((eq_of_heq htx) ▸ htC)
    have _ : NormalSpace (Σ i : I, K i) := normalSpace_sigma K
    have hcl_disj := disjoint_closure_stoneCechUnit_image_of_disjoint hZ_closed
      (isClosed_sigmaPartialSection K x J) hZX_disj
    have hΦw_cl : Φ w ∈ closure (stoneCechUnit '' Z) := by
      rw [sigmaFibre_eq_iInter_closure] at hwF
      have himg : Φ '' (stoneCechUnit '' sigmaSubsum L J) ⊆ stoneCechUnit '' Z := by
        rintro _ ⟨_, ⟨⟨i, ⟨t, ht⟩⟩, hiJ, rfl⟩, rfl⟩
        exact ⟨⟨i, t⟩, ⟨hiJ, ht⟩,
          (stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp hincl) ⟨i, ⟨t, ht⟩⟩).symm⟩
      exact closure_mono himg
        (image_closure_subset_closure_image hΦ_cont ⟨w, Set.mem_iInter₂.mp hwF J hD, rfl⟩)
    have hx_cl : sigmaUltralimit K x U ∈
        closure (stoneCechUnit '' ((fun i : I ↦ (⟨i, x i⟩ : Σ j, K j)) '' J)) := by
      have himg : (fun i : I ↦ (stoneCechUnit ⟨i, x i⟩ : StoneCech (Σ j, K j))) '' J =
          stoneCechUnit '' ((fun i : I ↦ (⟨i, x i⟩ : Σ j, K j)) '' J) := by
        rw [← Set.image_comp]; rfl
      exact himg ▸ sigmaUltralimit_mem_closure_image K x hD
    have hΦw_eq : Φ w = sigmaUltralimit K x U := Set.mem_singleton_iff.mp hEq
    exact Set.disjoint_left.mp hcl_disj hΦw_cl (hΦw_eq.symm ▸ hx_cl)
  let C : Set (StoneCech (Σ i : I, K i)) := ⋃ y : Sec, band y
  have hC_conn : IsConnected C :=
    ⟨⟨sigmaUltralimit K p U, Set.mem_iUnion.mpr ⟨⟨p, hp_mem⟩, (hband_prop ⟨p, hp_mem⟩).2.1⟩⟩,
      isPreconnected_iUnion ⟨sigmaUltralimit K p U,
        Set.mem_iInter.mpr fun y ↦ (hband_prop y).2.1⟩
        fun y ↦ (hband_prop y).1.isPreconnected⟩
  have hC_sub : C ⊆ sigmaFibre K U \ {sigmaUltralimit K x U} :=
    Set.iUnion_subset fun y ↦ (hband_prop y).2.2.2
  have hF_sub_clC : sigmaFibre K U ⊆ closure C := fun z hzF ↦ by
    rw [mem_closure_iff]
    intro W hW hzW
    have _ : NormalSpace (StoneCech (Σ i : I, K i)) := NormalSpace.of_compactSpace_r1Space
    obtain ⟨φ, hφ_cont, hφz, hφWc⟩ :=
      CompletelyRegularSpace.completely_regular z Wᶜ hW.isClosed_compl (by simp [hzW])
    let J' : Set I :=
      {i ∈ J | ∃ t ∈ D i, (φ (stoneCechUnit (⟨i, t⟩ : Σ j, K j)) : ℝ) < 1 / 2}
    have hJ' : J' ∈ U := by
      by_contra hnot
      have hcompl : J \ J' ∈ U :=
        U.inter_mem hD (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
      have hzcl : z ∈ closure (stoneCechUnit '' sigmaSubsum K (J \ J')) := by
        rw [sigmaFibre_eq_iInter_closure] at hzF
        exact Set.mem_iInter₂.mp hzF (J \ J') hcompl
      have hopen : IsOpen {w : StoneCech (Σ i : I, K i) | (φ w : ℝ) < 1 / 2} :=
        isOpen_Iio.preimage (continuous_subtype_val.comp hφ_cont)
      obtain ⟨_, ⟨hw_lt, ⟨⟨i, t⟩, ⟨hiJ, hiNot⟩, rfl⟩⟩⟩ :=
        mem_closure_iff.mp hzcl _ hopen (by rw [hφz]; norm_num : (φ z : ℝ) < 1 / 2)
      obtain ⟨s, hs_lt, hs_D⟩ := (hD_spec i hiJ).1.inter_open_nonempty _
        (hopen.preimage (continuous_stoneCechUnit.comp continuous_sigmaMk)) ⟨t, hw_lt⟩
      exact hiNot ⟨hiJ, s, hs_D, hs_lt⟩
    let y : ∀ i : I, K i := fun i ↦ if h : i ∈ J' then h.2.choose else p i
    have hy_D : ∀ i ∈ J, y i ∈ D i := fun i hiJ ↦ by
      by_cases h : i ∈ J'
      · simp only [y, h, ↓reduceDIte]; exact h.2.choose_spec.1
      · simp only [y, h, ↓reduceDIte]; exact hp_mem i hiJ
    have hφ_le : (φ (sigmaUltralimit K y U) : ℝ) ≤ 1 / 2 := by
      refine (closure_minimal ?_ (isClosed_Iic.preimage (continuous_subtype_val.comp hφ_cont)))
        (sigmaUltralimit_mem_closure_image K y hJ')
      rintro _ ⟨i, hiJ', rfl⟩
      simp only [y, hiJ', ↓reduceDIte]
      exact hiJ'.2.choose_spec.2.le
    refine ⟨sigmaUltralimit K y U, ?_,
      Set.mem_iUnion.mpr ⟨⟨y, hy_D⟩, (hband_prop ⟨y, hy_D⟩).2.2.1⟩⟩
    by_contra hnotW
    have h1 : (φ (sigmaUltralimit K y U) : ℝ) = 1 := congrArg Subtype.val (hφWc hnotW)
    linarith
  exact hC_conn.subset_closure hC_sub (Set.sdiff_subset.trans hF_sub_clC)

/-- **Non-cut-point criterion via dense continuum-wise connected subsets**: under the hypothesis of
`isConnected_sigmaFibre_diff_of_dense_continuumConnected`, $x_U$ is not a cut-point of $K_U$. -/
theorem not_isCutPoint_sigmaUltralimit_of_dense_continuumConnected
    [∀ i, CompactSpace (K i)] [∀ i, ConnectedSpace (K i)] [∀ i, T2Space (K i)]
    {x : ∀ i : I, K i} {U : Ultrafilter I}
    (hD : {i : I | ∃ D : Set (K i), Dense D ∧ x i ∉ D ∧
      ∀ a ∈ D, ∀ b ∈ D, ∃ C : Set (K i), IsContinuum C ∧ a ∈ C ∧ b ∈ C ∧ x i ∉ C} ∈ U) :
    ¬ Set.IsCutPoint (sigmaFibre K U) (sigmaUltralimit K x U) :=
  fun hcut ↦ hcut.2.2 (isConnected_sigmaFibre_diff_of_dense_continuumConnected K hD).isPreconnected

/-- In a compact Hausdorff locally connected space, any two points of a connected open subset lie
in a subcontinuum contained in that open subset. -/
private theorem exists_isContinuum_subset_of_locallyConnected_isOpen {Y : Type v}
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    {O : Set Y} (hO_open : IsOpen O) (hO_conn : IsConnected O) {a b : Y}
    (ha : a ∈ O) (hb : b ∈ O) :
    ∃ C : Set Y, IsContinuum C ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ O := by
  let E : Set Y := {y ∈ O | ∃ C : Set Y, IsContinuum C ∧ a ∈ C ∧ y ∈ C ∧ C ⊆ O}
  have _ : NormalSpace Y := NormalSpace.of_compactSpace_r1Space
  have hnbhd : ∀ y ∈ O, ∃ W : Set Y, IsOpen W ∧ IsConnected W ∧ y ∈ W ∧ closure W ⊆ O := by
    intro y hyO
    obtain ⟨V, hV_open, hyV, hclV⟩ :=
      normal_exists_closure_subset isClosed_singleton hO_open (Set.singleton_subset_iff.mpr hyO)
    obtain ⟨W, ⟨hW_open, hyW, hW_conn⟩, hWV⟩ :=
      (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp (hV_open.mem_nhds (hyV rfl))
    exact ⟨W, hW_open, hW_conn, hyW, (closure_mono hWV).trans hclV⟩
  have hE_open : IsOpen E := isOpen_iff_forall_mem_open.mpr fun y ⟨hyO, C, hC, haC, hyC, hCO⟩ ↦ by
    obtain ⟨W, hW_open, hW_conn, hyW, hclW⟩ := hnbhd y hyO
    refine ⟨W, fun z hzW ↦ ⟨hclW (subset_closure hzW), C ∪ closure W,
      ⟨⟨a, Or.inl haC⟩, hC.isCompact.union isClosed_closure.isCompact,
        hC.isConnected.union ⟨y, hyC, subset_closure hyW⟩ hW_conn.closure⟩,
      Or.inl haC, Or.inr (subset_closure hzW), Set.union_subset hCO hclW⟩, hW_open, hyW⟩
  have hEc_open : IsOpen (O \ E) := isOpen_iff_forall_mem_open.mpr fun y ⟨hyO, hyNotE⟩ ↦ by
    obtain ⟨W, hW_open, hW_conn, hyW, hclW⟩ := hnbhd y hyO
    refine ⟨W, fun z hzW ↦ ⟨hclW (subset_closure hzW), fun ⟨_, C, hC, haC, hzC, hCO⟩ ↦
      hyNotE ⟨hyO, C ∪ closure W,
        ⟨⟨a, Or.inl haC⟩, hC.isCompact.union isClosed_closure.isCompact,
          hC.isConnected.union ⟨z, hzC, subset_closure hzW⟩ hW_conn.closure⟩,
        Or.inl haC, Or.inr (subset_closure hyW), Set.union_subset hCO hclW⟩⟩, hW_open, hyW⟩
  have haE : a ∈ E := ⟨ha, {a}, ⟨⟨a, rfl⟩, isCompact_singleton, isConnected_singleton⟩,
    rfl, rfl, Set.singleton_subset_iff.mpr ha⟩
  have hO_sub : O ⊆ E ∪ (O \ E) := fun y hy ↦ by
    by_cases h : y ∈ E; exacts [Or.inl h, Or.inr ⟨hy, h⟩]
  have hO_disj : O ∩ (E ∩ (O \ E)) = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hyE _ h ↦ h hyE
  rcases isPreconnected_iff_subset_of_disjoint.mp hO_conn.isPreconnected E (O \ E)
      hE_open hEc_open hO_sub hO_disj with hsubE | hsubEc
  · exact (hsubE hb).2
  · exact ((hsubEc ha).2 haE).elim

/-- **Cut-point characterization for sums of locally connected continua (Hart Lemma 2.3)**:
if every summand $K_i$ is a locally connected continuum, then for every section $x : \forall i, K_i$
and ultrafilter $U \in \mathrm{Ultrafilter}\ I$, the ultralimit $x_U$ is a cut-point of $K_U$ if
and only if $\{i \in I \mid x_i \text{ is a cut-point of } K_i\} \in U$. -/
theorem isCutPoint_sigmaUltralimit_iff_of_locallyConnected
    [∀ i, CompactSpace (K i)] [∀ i, ConnectedSpace (K i)]
    [∀ i, T2Space (K i)] [∀ i, LocallyConnectedSpace (K i)]
    (x : ∀ i : I, K i) (U : Ultrafilter I) :
    Set.IsCutPoint (sigmaFibre K U) (sigmaUltralimit K x U) ↔
      {i : I | Set.IsCutPoint (Set.univ : Set (K i)) (x i)} ∈ U := by
  refine ⟨fun hcut ↦ ?_, isCutPoint_sigmaUltralimit_of_mem K⟩
  by_contra hnot
  let J : Set I := {i : I | ¬ Set.IsCutPoint (Set.univ : Set (K i)) (x i)}
  have hJ : J ∈ U := by
    simpa only [J, Set.compl_ofPred] using Ultrafilter.compl_mem_iff_notMem.mpr hnot
  let J₀ : Set I := {i ∈ J | ∀ y : K i, y = x i}
  let J₁ : Set I := {i ∈ J | ∃ y : K i, y ≠ x i}
  have hJ_split : J = J₀ ∪ J₁ := by
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, J₀, J₁]
    exact ⟨fun hi ↦ (em (∀ y : K i, y = x i)).imp (fun h ↦ ⟨hi, h⟩)
        (fun h ↦ ⟨hi, by push Not at h; exact h⟩),
      fun h ↦ h.elim And.left And.left⟩
  rcases Ultrafilter.union_mem_iff.mp (hJ_split ▸ hJ) with hJ₀ | hJ₁
  · have hsub_sing : sigmaFibre K U ⊆ {sigmaUltralimit K x U} := fun z hzF ↦ by
      rw [← sigmaFibre_inter_closure_range_eq_singleton K x U]
      refine ⟨hzF, ?_⟩
      rw [sigmaFibre_eq_iInter_closure] at hzF
      refine closure_mono ?_ (Set.mem_iInter₂.mp hzF J₀ hJ₀)
      rintro _ ⟨⟨i, t⟩, ⟨_, ht_eq⟩, rfl⟩
      exact ⟨i, by rw [ht_eq t]⟩
    have hempty : sigmaFibre K U \ {sigmaUltralimit K x U} = ∅ :=
      Set.sdiff_eq_empty.mpr hsub_sing
    exact hcut.2.2 (hempty ▸ isPreconnected_empty)
  · refine not_isCutPoint_sigmaUltralimit_of_dense_continuumConnected K
      (Filter.mem_of_superset hJ₁ fun i ⟨hiJ, y, hyne⟩ ↦ ?_) hcut
    have hpre : IsPreconnected ((Set.univ : Set (K i)) \ {x i}) := by
      by_contra hnp
      exact hiJ ⟨Set.mem_univ (x i), isConnected_univ, hnp⟩
    have hconn : IsConnected ((Set.univ : Set (K i)) \ {x i}) :=
      ⟨⟨y, Set.mem_univ y, hyne⟩, hpre⟩
    have hopen : IsOpen ((Set.univ : Set (K i)) \ {x i}) :=
      isOpen_univ.sdiff isClosed_singleton
    have hdense : Dense ((Set.univ : Set (K i)) \ {x i}) := by
      rw [dense_iff_closure_eq]
      refine Subset.antisymm (Set.subset_univ _) fun t _ ↦ ?_
      by_cases htx : t = x i
      · subst htx
        by_contra hnotcl
        have hopen_sing : IsOpen ({x i} : Set (K i)) := by
          have heq : ({x i} : Set (K i)) = (closure ((Set.univ : Set (K i)) \ {x i}))ᶜ := by
            ext w
            simp only [Set.mem_compl_iff]
            exact ⟨fun h ↦ h ▸ hnotcl, fun hw ↦ by
              by_contra hne
              exact hw (subset_closure ⟨Set.mem_univ w, hne⟩)⟩
          rw [heq]; exact isClosed_closure.isOpen_compl
        have hclopen : IsClopen ({x i} : Set (K i)) := ⟨isClosed_singleton, hopen_sing⟩
        rcases isClopen_iff.mp hclopen with hemp | huniv
        · exact Set.singleton_ne_empty (x i) hemp
        · exact hyne (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y))
      · exact subset_closure ⟨Set.mem_univ t, htx⟩
    refine ⟨(Set.univ : Set (K i)) \ {x i}, hdense, fun h ↦ h.2 rfl, fun a ha b hb ↦ ?_⟩
    obtain ⟨C, hC, haC, hbC, hCsub⟩ :=
      exists_isContinuum_subset_of_locallyConnected_isOpen hopen hconn ha hb
    exact ⟨C, hC, haC, hbC, fun hxC ↦ (hCsub hxC).2 rfl⟩

end TopologicalSum

/-! ### 2. Non-standard intervals $\mathbb{I}_U$, Hart Prop. 2.6, Corollary 4.7, and Lemma 4.6 -/

section NonstandardInterval

variable {I : Type u}

/-- The topological sum $\bigoplus_{i \in I} [0, 1]$ of unit intervals indexed by $I$. -/
abbrev intervalSum (I : Type u) : Type u := Σ _ : I, unitInterval

/-- The Stone--Čech projection $\beta\pi : \beta\bigl(\bigoplus_{i \in I} [0, 1]\bigr) \to
\mathrm{Ultrafilter}\ I$. -/
noncomputable def intervalBetaProj : StoneCech (intervalSum I) → Ultrafilter I :=
  sigmaBetaProj (fun _ : I ↦ unitInterval)

theorem intervalBetaProj_def :
    (intervalBetaProj : StoneCech (intervalSum I) → Ultrafilter I) =
      sigmaBetaProj (fun _ : I ↦ unitInterval) := rfl

@[continuity, fun_prop]
theorem continuous_intervalBetaProj : Continuous (intervalBetaProj (I := I)) :=
  continuous_sigmaBetaProj _

@[simp, grind =]
theorem intervalBetaProj_stoneCechUnit (p : intervalSum I) :
    intervalBetaProj (stoneCechUnit p) = pure p.1 := sigmaBetaProj_stoneCechUnit _ p

/-- The non-standard unit interval $\mathbb{I}_U := (\beta\pi)^{-1}(\{U\}) \subseteq
\beta\bigl(\bigoplus_{i \in I} [0, 1]\bigr)$ associated with an ultrafilter
$U \in \mathrm{Ultrafilter}\ I$. -/
noncomputable def intervalFibre (U : Ultrafilter I) : Set (StoneCech (intervalSum I)) :=
  sigmaFibre (fun _ : I ↦ unitInterval) U

theorem intervalFibre_def (U : Ultrafilter I) :
    intervalFibre U = sigmaFibre (fun _ : I ↦ unitInterval) U := rfl

@[simp, grind =]
theorem mem_intervalFibre_iff {U : Ultrafilter I} {z : StoneCech (intervalSum I)} :
    z ∈ intervalFibre U ↔ intervalBetaProj z = U := Iff.rfl

/-- Every non-standard unit interval $\mathbb{I}_U$ is a continuum. -/
theorem isContinuum_intervalFibre (U : Ultrafilter I) : IsContinuum (intervalFibre U) :=
  isContinuum_sigmaFibre (fun _ : I ↦ unitInterval) U

/-- The connected components of $\beta\bigl(\bigoplus_{i \in I} [0, 1]\bigr)$ are precisely the
non-standard unit intervals $\mathbb{I}_U$. -/
theorem connectedComponent_eq_intervalFibre (z : StoneCech (intervalSum I)) :
    connectedComponent z = intervalFibre (intervalBetaProj z) :=
  connectedComponent_eq_sigmaFibre (fun _ : I ↦ unitInterval) z

/-- The standard point $x_U \in \mathbb{I}_U$ determined by a family $x : I \to [0, 1]$ and an
ultrafilter $U \in \mathrm{Ultrafilter}\ I$. -/
noncomputable def intervalUltralimit (x : I → unitInterval) (U : Ultrafilter I) :
    StoneCech (intervalSum I) := sigmaUltralimit (fun _ : I ↦ unitInterval) x U

theorem intervalUltralimit_def (x : I → unitInterval) (U : Ultrafilter I) :
    intervalUltralimit x U = sigmaUltralimit (fun _ : I ↦ unitInterval) x U := rfl

@[simp, grind =]
theorem intervalUltralimit_pure (x : I → unitInterval) (i : I) :
    intervalUltralimit x (pure i) = stoneCechUnit ⟨i, x i⟩ := sigmaUltralimit_pure _ x i

@[simp, grind =]
theorem intervalBetaProj_intervalUltralimit (x : I → unitInterval) (U : Ultrafilter I) :
    intervalBetaProj (intervalUltralimit x U) = U := sigmaBetaProj_sigmaUltralimit _ x U

/-- Every standard point `intervalUltralimit x U` lies in `intervalFibre U`. -/
theorem intervalUltralimit_mem_intervalFibre (x : I → unitInterval) (U : Ultrafilter I) :
    intervalUltralimit x U ∈ intervalFibre U := sigmaUltralimit_mem_sigmaFibre _ x U

/-- `intervalUltralimit x U` depends only on the germ of `x` modulo `U`. -/
theorem intervalUltralimit_congr {x y : I → unitInterval} {U : Ultrafilter I}
    (hxy : {i : I | x i = y i} ∈ U) : intervalUltralimit x U = intervalUltralimit y U :=
  sigmaUltralimit_congr _ hxy

/-- The left endpoint $0_U \in \mathbb{I}_U$. -/
noncomputable def intervalZero (U : Ultrafilter I) : StoneCech (intervalSum I) :=
  intervalUltralimit (fun _ ↦ (0 : unitInterval)) U

theorem intervalZero_def (U : Ultrafilter I) :
    intervalZero U = intervalUltralimit (fun _ ↦ (0 : unitInterval)) U := rfl

@[simp, grind =]
theorem intervalZero_pure (i : I) :
    intervalZero (pure i) = stoneCechUnit (⟨i, (0 : unitInterval)⟩ : intervalSum I) :=
  intervalUltralimit_pure _ i

@[simp, grind =]
theorem intervalBetaProj_intervalZero (U : Ultrafilter I) : intervalBetaProj (intervalZero U) = U :=
  intervalBetaProj_intervalUltralimit _ U

theorem intervalZero_mem_intervalFibre (U : Ultrafilter I) : intervalZero U ∈ intervalFibre U :=
  intervalUltralimit_mem_intervalFibre _ U

/-- The right endpoint $1_U \in \mathbb{I}_U$. -/
noncomputable def intervalOne (U : Ultrafilter I) : StoneCech (intervalSum I) :=
  intervalUltralimit (fun _ ↦ (1 : unitInterval)) U

theorem intervalOne_def (U : Ultrafilter I) :
    intervalOne U = intervalUltralimit (fun _ ↦ (1 : unitInterval)) U := rfl

@[simp, grind =]
theorem intervalOne_pure (i : I) :
    intervalOne (pure i) = stoneCechUnit (⟨i, (1 : unitInterval)⟩ : intervalSum I) :=
  intervalUltralimit_pure _ i

@[simp, grind =]
theorem intervalBetaProj_intervalOne (U : Ultrafilter I) : intervalBetaProj (intervalOne U) = U :=
  intervalBetaProj_intervalUltralimit _ U

theorem intervalOne_mem_intervalFibre (U : Ultrafilter I) : intervalOne U ∈ intervalFibre U :=
  intervalUltralimit_mem_intervalFibre _ U

private noncomputable def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfUnit_mem_Ioo : halfUnit ∈ Set.Ioo (0 : unitInterval) 1 := by
  change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num

/-- The midpoint $(1/2)_U \in \mathbb{I}_U$. -/
noncomputable def intervalHalf (U : Ultrafilter I) : StoneCech (intervalSum I) :=
  intervalUltralimit (fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) U

theorem intervalHalf_def (U : Ultrafilter I) :
    intervalHalf U =
      intervalUltralimit (fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) U := rfl

@[simp, grind =]
theorem intervalBetaProj_intervalHalf (U : Ultrafilter I) : intervalBetaProj (intervalHalf U) = U :=
  intervalBetaProj_intervalUltralimit _ U

theorem intervalHalf_mem_intervalFibre (U : Ultrafilter I) : intervalHalf U ∈ intervalFibre U :=
  intervalUltralimit_mem_intervalFibre _ U

private noncomputable def intervalCoordProj : StoneCech (intervalSum I) → unitInterval :=
  stoneCechExtend (g := fun p : intervalSum I ↦ p.2)
    (continuous_sigma_iff.mpr fun _ ↦ continuous_id)

private theorem intervalCoordProj_const (c : unitInterval) (U : Ultrafilter I) :
    intervalCoordProj (intervalUltralimit (fun _ : I ↦ c) U) = c := by
  have hcomp : intervalCoordProj ∘
      ultrafilterPointLim (fun i : I ↦ (stoneCechUnit ⟨i, c⟩ : StoneCech (intervalSum I))) =
      fun _ ↦ c :=
    Continuous.ext_on denseRange_pure
      ((continuous_stoneCechExtend _).comp (continuous_ultrafilterPointLim _)) continuous_const
      (by rintro _ ⟨i, rfl⟩; simp [intervalCoordProj])
  exact congrFun hcomp U

/-- The left and right endpoints of $\mathbb{I}_U$ are distinct: $0_U \ne 1_U$. -/
theorem intervalZero_ne_intervalOne (U : Ultrafilter I) :
    intervalZero U ≠ intervalOne U := fun h ↦
  zero_ne_one ((intervalCoordProj_const 0 U).symm.trans
    ((congrArg intervalCoordProj h).trans (intervalCoordProj_const 1 U)))

/-- The punctured (open) non-standard interval $\check{\mathbb{I}}_U := \mathbb{I}_U \setminus
\{0_U, 1_U\}$. -/
noncomputable def openIntervalFibre (U : Ultrafilter I) : Set (StoneCech (intervalSum I)) :=
  intervalFibre U \ {intervalZero U, intervalOne U}

theorem openIntervalFibre_def (U : Ultrafilter I) :
    openIntervalFibre U = intervalFibre U \ {intervalZero U, intervalOne U} := rfl

@[simp, grind =]
theorem mem_openIntervalFibre_iff {U : Ultrafilter I} {z : StoneCech (intervalSum I)} :
    z ∈ openIntervalFibre U ↔ z ∈ intervalFibre U ∧ z ≠ intervalZero U ∧ z ≠ intervalOne U := by
  simp [openIntervalFibre_def, not_or]

/-- The set $P_U := \{x_U \mid x : I \to [0, 1]\}$ of standard points in $\mathbb{I}_U$. -/
noncomputable def standardPoints (U : Ultrafilter I) : Set (StoneCech (intervalSum I)) :=
  Set.range fun x : I → unitInterval ↦ intervalUltralimit x U

theorem standardPoints_def (U : Ultrafilter I) :
    standardPoints U = Set.range fun x : I → unitInterval ↦ intervalUltralimit x U := rfl

@[simp, grind =]
theorem mem_standardPoints_iff {U : Ultrafilter I} {z : StoneCech (intervalSum I)} :
    z ∈ standardPoints U ↔ ∃ x : I → unitInterval, intervalUltralimit x U = z := Iff.rfl

theorem standardPoints_subset_intervalFibre (U : Ultrafilter I) :
    standardPoints U ⊆ intervalFibre U := by
  rintro _ ⟨x, rfl⟩; exact intervalUltralimit_mem_intervalFibre x U

/-- The set $P_U \setminus \{0_U, 1_U\}$ of interior standard points in $\mathbb{I}_U$. -/
noncomputable def standardInteriorPoints (U : Ultrafilter I) : Set (StoneCech (intervalSum I)) :=
  standardPoints U \ {intervalZero U, intervalOne U}

theorem standardInteriorPoints_def (U : Ultrafilter I) :
    standardInteriorPoints U = standardPoints U \ {intervalZero U, intervalOne U} := rfl

@[simp, grind =]
theorem mem_standardInteriorPoints_iff {U : Ultrafilter I} {z : StoneCech (intervalSum I)} :
    z ∈ standardInteriorPoints U ↔
      z ∈ standardPoints U ∧ z ≠ intervalZero U ∧ z ≠ intervalOne U := by
  simp [standardInteriorPoints_def, not_or]

theorem standardInteriorPoints_subset_openIntervalFibre (U : Ultrafilter I) :
    standardInteriorPoints U ⊆ openIntervalFibre U :=
  Set.sdiff_subset_sdiff_left (standardPoints_subset_intervalFibre U)

/-- Two standard points `intervalUltralimit x U` and `intervalUltralimit y U` are equal if and
only if $\{i \in I \mid x_i = y_i\} \in U$. -/
theorem intervalUltralimit_eq_iff {x y : I → unitInterval} {U : Ultrafilter I} :
    intervalUltralimit x U = intervalUltralimit y U ↔ {i : I | x i = y i} ∈ U :=
  sigmaUltralimit_eq_iff (fun _ : I ↦ unitInterval)

/-- A standard point `intervalUltralimit x U` belongs to `standardInteriorPoints U` if and only if
$\{i \in I \mid x_i \in (0, 1)\} \in U$. -/
theorem intervalUltralimit_mem_standardInteriorPoints_iff {x : I → unitInterval}
    {U : Ultrafilter I} :
    intervalUltralimit x U ∈ standardInteriorPoints U ↔
      {i : I | x i ∈ Set.Ioo (0 : unitInterval) 1} ∈ U := by
  rw [mem_standardInteriorPoints_iff, mem_standardPoints_iff]
  have h0 : intervalUltralimit x U ≠ intervalZero U ↔ {i : I | x i ≠ 0} ∈ U := by
    rw [intervalZero_def, ne_eq, intervalUltralimit_eq_iff, ← Ultrafilter.compl_mem_iff_notMem]; rfl
  have h1 : intervalUltralimit x U ≠ intervalOne U ↔ {i : I | x i ≠ 1} ∈ U := by
    rw [intervalOne_def, ne_eq, intervalUltralimit_eq_iff, ← Ultrafilter.compl_mem_iff_notMem]; rfl
  have hIoo : {i : I | x i ∈ Set.Ioo (0 : unitInterval) 1} =
      {i : I | x i ≠ 0} ∩ {i : I | x i ≠ 1} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_inter_iff, unitInterval.pos_iff_ne_zero,
      unitInterval.lt_one_iff_ne_one]
  rw [h0, h1, hIoo]
  exact ⟨fun h ↦ U.inter_mem h.2.1 h.2.2,
    fun h ↦ ⟨⟨x, rfl⟩, Filter.mem_of_superset h Set.inter_subset_left,
      Filter.mem_of_superset h Set.inter_subset_right⟩⟩

/-- Modify a section `x` outside `Set.Ioo 0 1` to `halfUnit`, preserving its ultralimit when
`{i | x i ∈ Set.Ioo 0 1} ∈ U`. -/
private theorem exists_forall_mem_Ioo_intervalUltralimit_eq {x : I → unitInterval}
    {U : Ultrafilter I} (hIoo : {i : I | x i ∈ Set.Ioo (0 : unitInterval) 1} ∈ U) :
    ∃ x' : I → unitInterval, (∀ i, x' i ∈ Set.Ioo (0 : unitInterval) 1) ∧
      intervalUltralimit x U = intervalUltralimit x' U := by
  classical
  let x' : I → unitInterval := fun i ↦
    if x i ∈ Set.Ioo (0 : unitInterval) 1 then x i else halfUnit
  refine ⟨x', fun i ↦ by dsimp only [x']; split_ifs with hi; exacts [hi, halfUnit_mem_Ioo],
    intervalUltralimit_congr (Filter.mem_of_superset hIoo fun i hi ↦ ?_)⟩
  change x i = x' i
  have hi' : x i ∈ Set.Ioo (0 : unitInterval) 1 := hi
  simp only [x', hi', ↓reduceIte]

/-- **Density of interior standard points**: the set $P_U \setminus \{0_U, 1_U\}$ of interior
standard points is dense in the non-standard interval $\mathbb{I}_U$. -/
theorem closure_standardInteriorPoints_eq_intervalFibre (U : Ultrafilter I) :
    closure (standardInteriorPoints U) = intervalFibre U := by
  refine Subset.antisymm
    (closure_minimal
      ((standardInteriorPoints_subset_openIntervalFibre U).trans Set.sdiff_subset)
      (isClosed_sigmaFibre _ U)) ?_
  intro z hzF
  rw [mem_closure_iff]
  intro W hW hzW
  have _ : NormalSpace (StoneCech (intervalSum I)) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨φ, hφ_cont, hφz, hφWc⟩ :=
    CompletelyRegularSpace.completely_regular z Wᶜ hW.isClosed_compl (by simp [hzW])
  let J : Set I :=
    {i : I | ∃ t ∈ Set.Ioo (0 : unitInterval) 1, (φ (stoneCechUnit ⟨i, t⟩) : ℝ) < 1 / 2}
  have hJ : J ∈ U := by
    by_contra hJnot
    have hJc : Jᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hJnot
    have hzcl : z ∈ closure (stoneCechUnit '' sigmaSubsum (fun _ : I ↦ unitInterval) Jᶜ) := by
      rw [intervalFibre_def, sigmaFibre_eq_iInter_closure] at hzF
      exact Set.mem_iInter₂.mp hzF Jᶜ hJc
    have hopen : IsOpen {w : StoneCech (intervalSum I) | (φ w : ℝ) < 1 / 2} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp hφ_cont)
    obtain ⟨_, ⟨hw_lt, ⟨⟨i, t⟩, hiJc, rfl⟩⟩⟩ :=
      mem_closure_iff.mp hzcl _ hopen (by rw [hφz]; norm_num : (φ z : ℝ) < 1 / 2)
    have hdense_Ioo : Dense (Set.Ioo (0 : unitInterval) 1) := by
      rw [dense_iff_closure_eq, closure_Ioo (zero_ne_one (α := unitInterval)),
        ← unitInterval.univ_eq_Icc]
    obtain ⟨s, hs_lt, hs_Ioo⟩ := hdense_Ioo.inter_open_nonempty _
      (hopen.preimage (continuous_stoneCechUnit.comp continuous_sigmaMk)) ⟨t, hw_lt⟩
    exact hiJc ⟨s, hs_Ioo, hs_lt⟩
  classical
  let x : I → unitInterval := fun i ↦ if h : i ∈ J then Classical.choose h else halfUnit
  have hx_Ioo : ∀ i : I, x i ∈ Set.Ioo (0 : unitInterval) 1 := fun i ↦ by
    by_cases h : i ∈ J
    · simp only [x, h, ↓reduceDIte]; exact (Classical.choose_spec h).1
    · simp only [x, h, ↓reduceDIte]; exact halfUnit_mem_Ioo
  have hφ_le : (φ (intervalUltralimit x U) : ℝ) ≤ 1 / 2 := by
    have hsub_cl : closure ((fun i : I ↦
        (stoneCechUnit ⟨i, x i⟩ : StoneCech (intervalSum I))) '' J) ⊆
        {w : StoneCech (intervalSum I) | (φ w : ℝ) ≤ 1 / 2} := by
      refine closure_minimal ?_ (isClosed_Iic.preimage (continuous_subtype_val.comp hφ_cont))
      rintro _ ⟨i, hiJ, rfl⟩
      simp only [Set.mem_ofPred_eq, x, hiJ, ↓reduceDIte]
      exact (Classical.choose_spec hiJ).2.le
    exact hsub_cl (sigmaUltralimit_mem_closure_image _ x hJ)
  refine ⟨intervalUltralimit x U, ?_, intervalUltralimit_mem_standardInteriorPoints_iff.mpr
    (Filter.mem_of_superset U.univ_mem fun i _ ↦ hx_Ioo i)⟩
  by_contra hnotW
  have h1 : (φ (intervalUltralimit x U) : ℝ) = 1 := congrArg Subtype.val (hφWc hnotW)
  linarith

/-- The closed subband $\{(i, t) \mid t \in [\min(x_i, y_i), \max(x_i, y_i)]\}$ in
`intervalSum I`. -/
private def subbandSet (x y : I → unitInterval) : Set (intervalSum I) :=
  {p | p.2 ∈ Set.Icc (min (x p.1) (y p.1)) (max (x p.1) (y p.1))}

private theorem isClosed_subbandSet (x y : I → unitInterval) :
    IsClosed (subbandSet x y) :=
  isClosed_sigma_iff.mpr fun i ↦ by
    change IsClosed (Set.Icc (min (x i) (y i)) (max (x i) (y i)))
    exact isClosed_Icc

/-- The *subband continuum* between two sections $x, y : I \to [0, 1]$ along an ultrafilter
$U \in \mathrm{Ultrafilter}\ I$, defined as
$\bigcap_{J \in U} \overline{\eta(\{(i, t) \mid i \in J,\
t \in [\min(x_i, y_i), \max(x_i, y_i)]\})}$. -/
def subbandContinuum (x y : I → unitInterval) (U : Ultrafilter I) :
    Set (StoneCech (intervalSum I)) :=
  ⋂ J ∈ U,
    closure (stoneCechUnit ''
      {p : intervalSum I | p.1 ∈ J ∧ p.2 ∈ Set.Icc (min (x p.1) (y p.1)) (max (x p.1) (y p.1))})

theorem subbandContinuum_def (x y : I → unitInterval) (U : Ultrafilter I) :
    subbandContinuum x y U =
      ⋂ J ∈ U, closure (stoneCechUnit ''
        {p : intervalSum I |
          p.1 ∈ J ∧ p.2 ∈ Set.Icc (min (x p.1) (y p.1)) (max (x p.1) (y p.1))}) := rfl

@[simp, grind =]
theorem mem_subbandContinuum_iff {x y : I → unitInterval} {U : Ultrafilter I}
    {z : StoneCech (intervalSum I)} :
    z ∈ subbandContinuum x y U ↔
      ∀ J ∈ U, z ∈ closure (stoneCechUnit ''
        {p : intervalSum I |
          p.1 ∈ J ∧ p.2 ∈ Set.Icc (min (x p.1) (y p.1)) (max (x p.1) (y p.1))}) := by
  simp [subbandContinuum_def]

theorem subbandContinuum_subset_intervalFibre (x y : I → unitInterval) (U : Ultrafilter I) :
    subbandContinuum x y U ⊆ intervalFibre U := fun _ hz ↦ by
  rw [intervalFibre_def, sigmaFibre_eq_iInter_closure]
  refine Set.mem_iInter₂.mpr fun J hJ ↦
    closure_mono (Set.image_mono ?_) ((mem_subbandContinuum_iff.mp hz) J hJ)
  exact fun _ hp ↦ hp.1

theorem intervalUltralimit_left_mem_subbandContinuum (x y : I → unitInterval)
    (U : Ultrafilter I) :
    intervalUltralimit x U ∈ subbandContinuum x y U :=
  mem_subbandContinuum_iff.mpr fun J hJ ↦
    closure_mono (by rintro _ ⟨i, hiJ, rfl⟩; exact ⟨⟨i, x i⟩, ⟨hiJ, min_le_left _ _,
      le_max_left _ _⟩, rfl⟩) (sigmaUltralimit_mem_closure_image _ x hJ)

theorem intervalUltralimit_right_mem_subbandContinuum (x y : I → unitInterval)
    (U : Ultrafilter I) :
    intervalUltralimit y U ∈ subbandContinuum x y U :=
  mem_subbandContinuum_iff.mpr fun J hJ ↦
    closure_mono (by rintro _ ⟨i, hiJ, rfl⟩; exact ⟨⟨i, y i⟩, ⟨hiJ, min_le_right _ _,
      le_max_right _ _⟩, rfl⟩) (sigmaUltralimit_mem_closure_image _ y hJ)

/-- The subband `subbandContinuum x y U` is a continuum in `StoneCech (intervalSum I)` (being the
continuous image of a fiber of a sum of compact intervals `[min (x i) (y i), max (x i) (y i)]`). -/
theorem isContinuum_subbandContinuum (x y : I → unitInterval) (U : Ultrafilter I) :
    IsContinuum (subbandContinuum x y U) := by
  let L : I → Type := fun i ↦
    {t : unitInterval // t ∈ Set.Icc (min (x i) (y i)) (max (x i) (y i))}
  have _ : ∀ i, ConnectedSpace (L i) := fun i ↦
    Subtype.connectedSpace (isConnected_Icc (min_le_max : min (x i) (y i) ≤ max (x i) (y i)))
  let incl : (Σ i : I, L i) → intervalSum I := fun p ↦ ⟨p.1, p.2.1⟩
  have hincl_cont : Continuous incl :=
    continuous_sigma_iff.mpr fun _ ↦ continuous_sigmaMk.comp continuous_subtype_val
  let Φ : StoneCech (Σ i : I, L i) → StoneCech (intervalSum I) :=
    stoneCechExtend (continuous_stoneCechUnit.comp hincl_cont)
  have hΦ_cont : Continuous Φ := continuous_stoneCechExtend _
  have himg_eq : Φ '' sigmaFibre L U = subbandContinuum x y U := by
    have hΦ_subsum : ∀ J : Set I,
        Φ '' closure (stoneCechUnit '' sigmaSubsum L J) =
          closure (stoneCechUnit ''
            {p : intervalSum I |
              p.1 ∈ J ∧ p.2 ∈ Set.Icc (min (x p.1) (y p.1)) (max (x p.1) (y p.1))}) := fun J ↦ by
      have himg_raw : Φ '' (stoneCechUnit '' sigmaSubsum L J) =
          stoneCechUnit ''
            {p : intervalSum I |
              p.1 ∈ J ∧ p.2 ∈ Set.Icc (min (x p.1) (y p.1)) (max (x p.1) (y p.1))} := by
        ext z
        constructor
        · rintro ⟨_, ⟨⟨i, ⟨t, ht⟩⟩, hiJ, rfl⟩, rfl⟩
          exact ⟨⟨i, t⟩, ⟨hiJ, ht⟩,
            (stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp hincl_cont)
              ⟨i, ⟨t, ht⟩⟩).symm⟩
        · rintro ⟨⟨i, t⟩, ⟨hiJ, ht⟩, rfl⟩
          exact ⟨stoneCechUnit ⟨i, ⟨t, ht⟩⟩, ⟨⟨i, ⟨t, ht⟩⟩, hiJ, rfl⟩,
            stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp hincl_cont) ⟨i, ⟨t, ht⟩⟩⟩
      refine Subset.antisymm (himg_raw ▸ image_closure_subset_closure_image hΦ_cont)
        (closure_minimal (himg_raw ▸ Set.image_mono subset_closure)
          (isClosed_closure.isCompact.image hΦ_cont).isClosed)
    refine Subset.antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨w, hwF, rfl⟩
      rw [sigmaFibre_eq_iInter_closure] at hwF
      exact mem_subbandContinuum_iff.mpr fun J hJ ↦
        hΦ_subsum J ▸ Set.mem_image_of_mem Φ (Set.mem_iInter₂.mp hwF J hJ)
    · exact nonempty_sigmaFibre_inter_of_forall_mem L (isClosed_singleton.preimage hΦ_cont)
        fun J hJ ↦ by
          obtain ⟨w, hwcl, hwz⟩ := hΦ_subsum J ▸ (mem_subbandContinuum_iff.mp hz) J hJ
          exact ⟨w, hwcl, hwz⟩
  rw [← himg_eq]
  exact (isContinuum_sigmaFibre L U).image hΦ_cont.continuousOn

/-- If $x_i, y_i \in (0, 1)$ for all $i \in I$, then `subbandContinuum x y U` avoids both
endpoints $0_U$ and $1_U$, and therefore lies in `openIntervalFibre U`. -/
theorem subbandContinuum_subset_openIntervalFibre {x y : I → unitInterval}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : unitInterval) 1)
    (hy : ∀ i, y i ∈ Set.Ioo (0 : unitInterval) 1) (U : Ultrafilter I) :
    subbandContinuum x y U ⊆ openIntervalFibre U := by
  intro z hz
  rw [mem_openIntervalFibre_iff]
  have _ : NormalSpace (intervalSum I) := normalSpace_sigma _
  have hz_cl : z ∈ closure (stoneCechUnit '' subbandSet x y) := by
    refine closure_mono (Set.image_mono ?_)
      ((mem_subbandContinuum_iff.mp hz) Set.univ U.univ_mem)
    exact fun _ hp ↦ hp.2
  have havoid : ∀ (c : unitInterval),
      (∀ i, c ∉ Set.Icc (min (x i) (y i)) (max (x i) (y i))) →
      z ≠ intervalUltralimit (fun _ ↦ c) U := fun c hc hEq ↦ by
    have hZc : IsClosed (Set.range fun i : I ↦ (⟨i, c⟩ : intervalSum I)) := by
      simpa only [Set.image_univ] using
        isClosed_sigmaPartialSection (fun _ : I ↦ unitInterval) (fun _ : I ↦ c) univ
    have hdisj_raw : Disjoint (subbandSet x y)
        (Set.range fun i : I ↦ (⟨i, c⟩ : intervalSum I)) := by
      rw [Set.disjoint_iff]
      rintro ⟨i, t⟩ ⟨ht, ⟨j, hji⟩⟩
      obtain ⟨rfl, htc⟩ := Sigma.mk.inj_iff.mp hji
      exact hc j ((eq_of_heq htc) ▸ ht)
    have hc_cl : intervalUltralimit (fun _ ↦ c) U ∈
        closure (stoneCechUnit '' Set.range fun i : I ↦ (⟨i, c⟩ : intervalSum I)) := by
      rw [← Set.range_comp]
      exact sigmaUltralimit_mem_closure_range _ _ U
    exact Set.disjoint_left.mp
      (disjoint_closure_stoneCechUnit_image_of_disjoint (isClosed_subbandSet x y) hZc hdisj_raw)
      hz_cl (hEq ▸ hc_cl)
  exact ⟨subbandContinuum_subset_intervalFibre x y U hz,
    havoid 0 fun i h ↦ not_lt_of_ge h.1 (lt_min (hx i).1 (hy i).1),
    havoid 1 fun i h ↦ not_lt_of_ge h.2 (max_lt (hx i).2 (hy i).2)⟩

/-- **Connectedness of intermediate punctured non-standard intervals**:
every subset $S$ with $\check{\mathbb{I}}_U \subseteq S \subseteq \mathbb{I}_U$ is connected. -/
theorem isConnected_of_openIntervalFibre_subset {U : Ultrafilter I}
    {S : Set (StoneCech (intervalSum I))} (hlo : openIntervalFibre U ⊆ S)
    (hhi : S ⊆ intervalFibre U) : IsConnected S := by
  let C : Set (StoneCech (intervalSum I)) :=
    ⋃ (x : {x : I → unitInterval // ∀ i, x i ∈ Set.Ioo (0 : unitInterval) 1}),
      subbandContinuum x.1 (fun _ ↦ halfUnit) U
  have hmem_half : ∀ x : {x : I → unitInterval // ∀ i, x i ∈ Set.Ioo (0 : unitInterval) 1},
      intervalHalf U ∈ subbandContinuum x.1 (fun _ ↦ halfUnit) U := fun x ↦
    intervalHalf_def U ▸ intervalUltralimit_right_mem_subbandContinuum x.1 (fun _ ↦ halfUnit) U
  have hC_conn : IsConnected C :=
    ⟨⟨intervalHalf U, Set.mem_iUnion.mpr ⟨⟨fun _ ↦ halfUnit, fun _ ↦ halfUnit_mem_Ioo⟩,
        hmem_half _⟩⟩,
      isPreconnected_iUnion ⟨intervalHalf U, Set.mem_iInter.mpr hmem_half⟩ fun x ↦
        (isContinuum_subbandContinuum x.1 (fun _ ↦ halfUnit) U).isPreconnected⟩
  have hC_sub_open : C ⊆ openIntervalFibre U :=
    Set.iUnion_subset fun x ↦
      subbandContinuum_subset_openIntervalFibre x.2 (fun _ ↦ halfUnit_mem_Ioo) U
  have hInt_sub_C : standardInteriorPoints U ⊆ C := fun z hz ↦ by
    obtain ⟨⟨x, rfl⟩, -, -⟩ := mem_standardInteriorPoints_iff.mp hz
    obtain ⟨x', hx'_Ioo, hEq⟩ := exists_forall_mem_Ioo_intervalUltralimit_eq
      (intervalUltralimit_mem_standardInteriorPoints_iff.mp hz)
    change intervalUltralimit x U ∈ C
    rw [hEq]
    exact Set.mem_iUnion.mpr
      ⟨⟨x', hx'_Ioo⟩, intervalUltralimit_left_mem_subbandContinuum x' (fun _ ↦ halfUnit) U⟩
  exact hC_conn.subset_closure (hC_sub_open.trans hlo)
    (hhi.trans ((closure_standardInteriorPoints_eq_intervalFibre U).symm.subset.trans
      (closure_mono hInt_sub_C)))

/-- **Connectedness of the open non-standard interval**: $\check{\mathbb{I}}_U = \mathbb{I}_U
\setminus \{0_U, 1_U\}$ is connected. -/
theorem isConnected_openIntervalFibre (U : Ultrafilter I) :
    IsConnected (openIntervalFibre U) :=
  isConnected_of_openIntervalFibre_subset Subset.rfl Set.sdiff_subset

/-- **Connectedness of the half-open non-standard interval $\mathbb{I}_U \setminus \{0_U\}$**:
$\mathbb{I}_U \setminus \{0_U\}$ is connected. -/
theorem isConnected_intervalFibre_diff_zero (U : Ultrafilter I) :
    IsConnected (intervalFibre U \ {intervalZero U}) :=
  isConnected_of_openIntervalFibre_subset
    (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr (Or.inl rfl)))
    Set.sdiff_subset

/-- **Connectedness of the half-open non-standard interval $\mathbb{I}_U \setminus \{1_U\}$**:
$\mathbb{I}_U \setminus \{1_U\}$ is connected. -/
theorem isConnected_intervalFibre_diff_one (U : Ultrafilter I) :
    IsConnected (intervalFibre U \ {intervalOne U}) :=
  isConnected_of_openIntervalFibre_subset
    (Set.sdiff_subset_sdiff_right (Set.singleton_subset_iff.mpr (Or.inr rfl)))
    Set.sdiff_subset

/-- The left endpoint $0_U$ is not a cut-point of $\mathbb{I}_U$. -/
theorem not_isCutPoint_intervalZero (U : Ultrafilter I) :
    ¬ Set.IsCutPoint (intervalFibre U) (intervalZero U) :=
  fun h ↦ h.2.2 (isConnected_intervalFibre_diff_zero U).isPreconnected

/-- The right endpoint $1_U$ is not a cut-point of $\mathbb{I}_U$. -/
theorem not_isCutPoint_intervalOne (U : Ultrafilter I) :
    ¬ Set.IsCutPoint (intervalFibre U) (intervalOne U) :=
  fun h ↦ h.2.2 (isConnected_intervalFibre_diff_one U).isPreconnected

/-- If $x_i \in (0, 1)$ for all $i \in I$, then `intervalUltralimit x U` is a cut-point of
$\mathbb{I}_U$. -/
theorem isCutPoint_intervalUltralimit_of_forall_mem_Ioo {x : I → unitInterval}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : unitInterval) 1) (U : Ultrafilter I) :
    Set.IsCutPoint (intervalFibre U) (intervalUltralimit x U) :=
  isCutPoint_sigmaUltralimit_of_mem (fun _ : I ↦ unitInterval)
    (Filter.mem_of_superset U.univ_mem fun i _ ↦
      (Set.isCutPoint_univ_unitInterval_iff (x i)).mpr (hx i))

/-- **Cut-point criterion for standard points of $\mathbb{I}_U$**: a standard point
$x_U \in \mathbb{I}_U$ is a cut-point of $\mathbb{I}_U$ if and only if
$\{i \in I \mid x_i \in (0, 1)\} \in U$. -/
theorem isCutPoint_intervalUltralimit_iff_mem_Ioo (x : I → unitInterval) (U : Ultrafilter I) :
    Set.IsCutPoint (intervalFibre U) (intervalUltralimit x U) ↔
      {i : I | x i ∈ Set.Ioo (0 : unitInterval) 1} ∈ U := by
  constructor
  · intro hcut
    by_contra hnot
    have hcomp : {i : I | x i = 0} ∪ {i : I | x i = 1} ∈ U := by
      refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hnot) fun i hi ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at hi
      rcases hi with h0 | h1
      · exact Or.inl (le_antisymm h0 unitInterval.nonneg')
      · exact Or.inr (le_antisymm unitInterval.le_one' h1)
    rcases Ultrafilter.union_mem_iff.mp hcomp with h0 | h1
    · have hEq : intervalUltralimit x U = intervalZero U := intervalUltralimit_congr h0
      exact not_isCutPoint_intervalZero U (hEq ▸ hcut)
    · have hEq : intervalUltralimit x U = intervalOne U := intervalUltralimit_congr h1
      exact not_isCutPoint_intervalOne U (hEq ▸ hcut)
  · intro hIoo
    obtain ⟨x', hx'_Ioo, hEq⟩ := exists_forall_mem_Ioo_intervalUltralimit_eq hIoo
    rw [hEq]
    exact isCutPoint_intervalUltralimit_of_forall_mem_Ioo hx'_Ioo U

/-- **Cut-point characterization for non-standard intervals $\mathbb{I}_U$**:
for any family $x : I \to [0, 1]$ and ultrafilter $U \in \mathrm{Ultrafilter}\ I$, the point $x_U$
is a cut-point of $\mathbb{I}_U$ if and only if
$\{i \in I \mid x_i \text{ is a cut-point of } [0, 1]\} \in U$. -/
theorem isCutPoint_intervalUltralimit_iff (x : I → unitInterval) (U : Ultrafilter I) :
    Set.IsCutPoint (intervalFibre U) (intervalUltralimit x U) ↔
      {i : I | Set.IsCutPoint (Set.univ : Set unitInterval) (x i)} ∈ U := by
  simp only [Set.isCutPoint_univ_unitInterval_iff]
  exact isCutPoint_intervalUltralimit_iff_mem_Ioo x U

end NonstandardInterval

/-! ### 3. Nontrivial witnesses -/

section Witnesses

/-- **Positive witness**: for every ultrafilter $U$ on `ℕ`, the midpoint $(1/2)_U$ is a cut-point
of the non-standard unit interval $\mathbb{I}_U$. -/
theorem isCutPoint_intervalHalf_nat (U : Ultrafilter ℕ) :
    Set.IsCutPoint (intervalFibre U) (intervalHalf U) := by
  rw [intervalHalf_def, isCutPoint_intervalUltralimit_iff_mem_Ioo]
  exact Filter.mem_of_superset U.univ_mem fun _ _ ↦ halfUnit_mem_Ioo

/-- **Negative witness**: for every ultrafilter $U$ on `ℕ`, the endpoint $0_U$ is not a cut-point
of the non-standard unit interval $\mathbb{I}_U$. -/
theorem not_isCutPoint_intervalZero_nat (U : Ultrafilter ℕ) :
    ¬ Set.IsCutPoint (intervalFibre U) (intervalZero U) :=
  not_isCutPoint_intervalZero U

end Witnesses

end TopologicalSpace
