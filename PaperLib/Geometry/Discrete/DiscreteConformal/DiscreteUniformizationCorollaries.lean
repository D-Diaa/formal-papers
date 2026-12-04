module

public import PaperLib.Geometry.Discrete.DiscreteConformal.DiscreteUniformization

import PaperLib.Geometry.DiscreteConformal.DelaunayAsymptotics
import PaperLib.Meta.Megatheorem

/-!
# Gu–Luo–Sun–Wu Discrete Uniformization Corollaries and Kouřimská Energy Decomposition

This module establishes the variational, asymptotic, and curvature-realization corollaries of the
Gu–Luo–Sun–Wu Euclidean discrete uniformization theory

1. **Global subsequence extraction, Kouřimská energy decomposition, and variational
   curvature-target realization (under standard Lean axioms)**:
   - `PaperLib.DiscreteConformal.subsequence_kourimska_energy_decomposition`: for any finite cover
     of `V → ℝ` by Penner polyhedral Delaunay cones `cell j` on which `energy` agrees up to
     constants with `(cellTri j).luoSurfaceEnergy (· - refPt j)` and satisfies the topological
     Gauss–Bonnet shift law, every sequence `u : ℕ → V → ℝ` admits a strictly monotone subsequence
     `φ`, a cell index `j`, a minimum-achieving vertex `vStar`, and a convergent remainder `C → L`
     realizing the asymptotic decomposition
     `energy (u (φ m)) = C m + 2π (u (φ m) vStar * χ(S) + ∑ v, (u (φ m) v - u (φ m) vStar))`
     directly via spoke-Laplacian Delaunay convergence without any separate angle-subsequence step.
   - `PaperLib.DiscreteConformal.exists_vertexCurvature_eq_of_kourimska`: whenever `energy`
     additionally has Fréchet derivative `∑ v, (metricAt w).vertexCurvature v • proj v`, every
     curvature target `Kstar : V → ℝ` satisfying `∀ v, Kstar v < 2π` and `∑ v, Kstar v = 2π χ(S)`
     is realized by minimizing `Φ(u) = energy u - ∑ v, Kstar v * u v` on
     `{w | ∑ v, w v = 0 ∧ Φ w ≤ Φ 0}`.
2. **Discrete uniformization criterion, scale uniqueness, constant curvature, and GLSW Kouřimská
   corollary** (`@[megatheorem_corollary]` consequences derived from
   `glsw_discrete_uniformization` via `glsw_discrete_uniformization_variational` and
   `exists_vertexCurvature_eq_of_kourimska`):
   - `PaperLib.DiscreteConformal.exists_isDiscreteConformal_vertexCurvature_iff`
   - `PaperLib.DiscreteConformal.isMarkedIsometric_scale_of_isDiscreteConformal_vertexCurvature_eq`
   - `PaperLib.DiscreteConformal.exists_constant_vertexCurvature_of_eulerChar_lt_card`
   - `PaperLib.DiscreteConformal.exists_constant_vertexCurvature_of_eulerChar_nonpos`
   - `PaperLib.DiscreteConformal.exists_zero_vertexCurvature_of_eulerChar_eq_zero`
   - `PaperLib.DiscreteConformal.exists_constant_vertexCurvature_of_eulerChar_eq_two`
   - `PaperLib.DiscreteConformal.glsw_kourimska_subsequence_energy_decomposition`

## Main declarations

- `PaperLib.DiscreteConformal.subsequence_kourimska_energy_decomposition`
- `PaperLib.DiscreteConformal.exists_vertexCurvature_eq_of_kourimska`
- `PaperLib.DiscreteConformal.exists_isDiscreteConformal_vertexCurvature_iff`
- `PaperLib.DiscreteConformal.isMarkedIsometric_scale_of_isDiscreteConformal_vertexCurvature_eq`
- `PaperLib.DiscreteConformal.exists_constant_vertexCurvature_of_eulerChar_lt_card`
- `PaperLib.DiscreteConformal.exists_constant_vertexCurvature_of_eulerChar_nonpos`
- `PaperLib.DiscreteConformal.exists_zero_vertexCurvature_of_eulerChar_eq_zero`
- `PaperLib.DiscreteConformal.exists_constant_vertexCurvature_of_eulerChar_eq_two`
- `PaperLib.DiscreteConformal.glsw_kourimska_subsequence_energy_decomposition`
-/

public section

noncomputable section

open DiscreteConformal Filter Set Topology

namespace PaperLib.DiscreteConformal

/-! ### Part 1: Standard Lean axioms Global Subsequence Extraction and Kouřimská Energy
  Decomposition -/

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ m : ℕ, f (φ m) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  let e := @Nat.Subtype.orderIsoOfNat (f ⁻¹' {a}) ha
  exact ⟨a, fun m ↦ (e m).1, (Subtype.strictMono_coe _).comp e.strictMono, fun m ↦ (e m).2⟩

private lemma exists_strictMono_tendsto_trichotomy_of_finite {ι : Type*} [Finite ι]
    (f : ι → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ι,
      (∃ c : ℝ, Tendsto (fun m ↦ f i (φ m)) atTop (𝓝 c)) ∨
      Tendsto (fun m ↦ f i (φ m)) atTop atTop ∨
      Tendsto (fun m ↦ f i (φ m)) atTop atBot := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let x : ℕ → (ι → ℝ) := fun n i ↦ Real.arctan (f i n)
  have hx : ∀ n : ℕ, x n ∈ K := fun n i _ ↦
    ⟨(Real.neg_pi_div_two_lt_arctan (f i n)).le, (Real.arctan_lt_pi_div_two (f i n)).le⟩
  obtain ⟨y, hyK, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  refine ⟨φ, hφ, fun i ↦ ?_⟩
  have hyi : y i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := hyK i (Set.mem_univ i)
  have hlim_i : Tendsto (fun m ↦ Real.arctan (f i (φ m))) atTop (𝓝 (y i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  rcases hyi.1.eq_or_lt with hbot | hgt
  · right; right
    rw [tendsto_atBot]
    intro B
    have hmem : Set.Iio (Real.arctan B) ∈ 𝓝 (y i) := by
      rw [← hbot]
      exact isOpen_Iio.mem_nhds (Real.neg_pi_div_two_lt_arctan B)
    filter_upwards [hlim_i.eventually hmem] with m hm
    exact (Real.arctan_lt_arctan_iff.mp hm).le
  · rcases hyi.2.eq_or_lt with htop | hlt
    · right; left
      rw [tendsto_atTop]
      intro B
      have hmem : Set.Ioi (Real.arctan B) ∈ 𝓝 (y i) := by
        rw [htop]
        exact isOpen_Ioi.mem_nhds (Real.arctan_lt_pi_div_two B)
      filter_upwards [hlim_i.eventually hmem] with m hm
      exact (Real.arctan_lt_arctan_iff.mp hm).le
    · left
      refine ⟨Real.tan (y i), ?_⟩
      have htan :=
        (Real.continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hgt, hlt⟩)).tendsto.comp
          hlim_i
      exact htan.congr fun m ↦ Real.tan_arctan (f i (φ m))

/-- Given any finite cover of `V → ℝ` by Penner polyhedral cones `cell j` on which `energy` agrees
up to additive constants with `(cellTri j).luoSurfaceEnergy (· - refPt j)` and `cellTri j` is
admissible and Delaunay, together with the topological Gauss–Bonnet shift law for `energy`, every
sequence `u : ℕ → V → ℝ` admits a strictly monotone subsequence `φ`, a cell index `j`, a
minimum-achieving vertex `vStar`, and a convergent remainder `C → L` satisfying coordinate
trichotomy, difference dichotomy, two-of-three face-corner convergence, and the global Kouřimská
asymptotic energy decomposition. -/
theorem subsequence_kourimska_energy_decomposition
    {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    {energy : (V → ℝ) → ℝ} {k : ℕ} {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {refMetric : Fin k → PolyhedralMetric S embed}
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j →
      (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    (u : ℕ → V → ℝ) :
    ∃ (φ : ℕ → ℕ) (vStar : V) (j : Fin k) (C : ℕ → ℝ) (L : ℝ),
      StrictMono φ ∧
      (∀ m : ℕ, u (φ m) ∈ cell j) ∧
      (∀ (m : ℕ) (v : V), u (φ m) vStar ≤ u (φ m) v) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ u (φ m) v) atTop (𝓝 c)) ∨
        Tendsto (fun m ↦ u (φ m) v) atTop atTop ∨
        Tendsto (fun m ↦ u (φ m) v) atTop atBot) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ u (φ m) v - u (φ m) vStar) atTop (𝓝 c)) ∨
        Tendsto (fun m ↦ u (φ m) v - u (φ m) vStar) atTop atTop) ∧
      (∀ d : (cellTri j).G.D, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
        (∃ c₁ : ℝ, Tendsto
          (fun m ↦ u (φ m) ((cellTri j).vertEquiv (triCornerVert (cellTri j).G d i₁)) -
            u (φ m) vStar) atTop (𝓝 c₁)) ∧
        (∃ c₂ : ℝ, Tendsto
          (fun m ↦ u (φ m) ((cellTri j).vertEquiv (triCornerVert (cellTri j).G d i₂)) -
            u (φ m) vStar) atTop (𝓝 c₂))) ∧
      Tendsto C atTop (𝓝 L) ∧
      (∀ m : ℕ, energy (u (φ m)) =
        C m + 2 * Real.pi *
          (u (φ m) vStar * (TauCeti.eulerChar S : ℝ) +
            ∑ v : V, (u (φ m) v - u (φ m) vStar))) := by
  have hj_ex : ∀ n : ℕ, ∃ j : Fin k, u n ∈ cell j := fun n ↦ by
    have hmem : u n ∈ ⋃ j : Fin k, cell j := hcover.symm ▸ Set.mem_univ (u n)
    exact Set.mem_iUnion.mp hmem
  choose jSeq hjSeq using hj_ex
  obtain ⟨j, φ₁, hφ₁, hj_eq⟩ := exists_strictMono_const_of_finite jSeq
  have hmem₁ : ∀ m : ℕ, u (φ₁ m) ∈ cell j := fun m ↦ hj_eq m ▸ hjSeq (φ₁ m)
  have hv_ex : ∀ m : ℕ, ∃ v₀ : V, ∀ v : V, u (φ₁ m) v₀ ≤ u (φ₁ m) v := fun m ↦ by
    obtain ⟨v₀, -, hv₀⟩ := Finset.exists_min_image Finset.univ (u (φ₁ m)) Finset.univ_nonempty
    exact ⟨v₀, fun v ↦ hv₀ v (Finset.mem_univ v)⟩
  choose vSeq hvSeq using hv_ex
  obtain ⟨vStar, φ₂, hφ₂, hv_eq⟩ := exists_strictMono_const_of_finite vSeq
  have hmin₂ : ∀ (m : ℕ) (v : V), u (φ₁ (φ₂ m)) vStar ≤ u (φ₁ (φ₂ m)) v := fun m v ↦
    hv_eq m ▸ hvSeq (φ₂ m) v
  let seqPair : V ⊕ V → ℕ → ℝ := fun s m ↦
    match s with
    | Sum.inl v => u (φ₁ (φ₂ m)) v
    | Sum.inr v => u (φ₁ (φ₂ m)) v - u (φ₁ (φ₂ m)) vStar
  obtain ⟨φ₃, hφ₃, htri_all⟩ := exists_strictMono_tendsto_trichotomy_of_finite seqPair
  let φ : ℕ → ℕ := fun m ↦ φ₁ (φ₂ (φ₃ m))
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hmem : ∀ m : ℕ, u (φ m) ∈ cell j := fun m ↦ hmem₁ (φ₂ (φ₃ m))
  have hmin : ∀ (m : ℕ) (v : V), u (φ m) vStar ≤ u (φ m) v := fun m v ↦ hmin₂ (φ₃ m) v
  have htri_u : ∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ u (φ m) v) atTop (𝓝 c)) ∨
      Tendsto (fun m ↦ u (φ m) v) atTop atTop ∨
      Tendsto (fun m ↦ u (φ m) v) atTop atBot := fun v ↦ htri_all (Sum.inl v)
  let d : ℕ → V → ℝ := fun m v ↦ u (φ m) v - u (φ m) vStar
  have hd_dich : ∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ d m v) atTop (𝓝 c)) ∨
      Tendsto (fun m ↦ d m v) atTop atTop := fun v ↦ by
    rcases htri_all (Sum.inr v) with hconv | hatTop | hatBot
    · exact Or.inl hconv
    · exact Or.inr hatTop
    · exfalso
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atBot.mp hatBot) (-1))
      have hle : d M v ≤ -1 := hM M le_rfl
      have hnn : 0 ≤ d M v := sub_nonneg.mpr (hmin M v)
      linarith
  have hd_mem : ∀ m : ℕ, d m ∈ cell j := fun m ↦ by
    have hd_eq : d m = fun v ↦ u (φ m) v + (-u (φ m) vStar) := by ext v; dsimp [d]; ring
    rw [hd_eq]
    exact (hcone j).add_const_mem (hmem m) (-u (φ m) vStar)
  let w : ℕ → V → ℝ := fun m ↦ d m - refPt j
  have hw_adm : ∀ m : ℕ, (cellTri j).IsAdmissible (w m) := fun m ↦ (hcell j (hd_mem m)).1
  have hw_del : ∀ m : ℕ, (cellTri j).IsDelaunayAt (w m) := fun m ↦ (hcell j (hd_mem m)).2.1
  have hw_en : ∀ m : ℕ, energy (d m) - (cellTri j).luoSurfaceEnergy (w m) = energy (refPt j) :=
    fun m ↦ (hcell j (hd_mem m)).2.2
  have hw_dich : ∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ w m v) atTop (𝓝 c)) ∨
      Tendsto (fun m ↦ w m v) atTop atTop := fun v ↦ by
    rcases hd_dich v with ⟨c, hc⟩ | hatTop
    · exact Or.inl ⟨c - refPt j v, hc.sub_const (refPt j v)⟩
    · right
      exact (tendsto_atTop_add_const_right atTop (-refPt j v) hatTop).congr fun m ↦ by
        dsimp [w]; ring
  have hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun m ↦ w m v₀) atTop (𝓝 c₀) :=
    ⟨vStar, -refPt j vStar, by simp [w, d]⟩
  have hface_two : ∀ dart : (cellTri j).G.D, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
      (∃ c₁ : ℝ, Tendsto
        (fun m ↦ d m ((cellTri j).vertEquiv (triCornerVert (cellTri j).G dart i₁)))
        atTop (𝓝 c₁)) ∧
      (∃ c₂ : ℝ, Tendsto
        (fun m ↦ d m ((cellTri j).vertEquiv (triCornerVert (cellTri j).G dart i₂)))
        atTop (𝓝 c₂)) := fun dart ↦ by
    obtain ⟨idx, c₁, c₂, hc₁, hc₂⟩ :=
      (cellTri j).kourimska_face_two_convergent hw_adm hw_dich hconv₀ dart
    let v₁ := (cellTri j).vertEquiv (triCornerVert (cellTri j).G dart (idx + 1))
    let v₂ := (cellTri j).vertEquiv (triCornerVert (cellTri j).G dart (idx + 2))
    refine ⟨idx + 1, idx + 2, by fin_cases idx <;> decide, ?_, ?_⟩
    · exact ⟨c₁ + refPt j v₁, (hc₁.add_const (refPt j v₁)).congr fun m ↦ by dsimp [w, v₁]; ring⟩
    · exact ⟨c₂ + refPt j v₂, (hc₂.add_const (refPt j v₂)).congr fun m ↦ by dsimp [w, v₂]; ring⟩
  obtain ⟨LF, hLF⟩ :=
    (cellTri j).kourimska_sum_faceEnergy_tendsto_of_isDelaunayAt hw_adm hw_del hw_dich hconv₀
  let C : ℕ → ℝ := fun m ↦
    energy (refPt j) + (∑ f : (cellTri j).G.Face, (cellTri j).faceEnergy f (w m)) -
      2 * Real.pi * ∑ v : V, refPt j v
  let L : ℝ := energy (refPt j) + LF - 2 * Real.pi * ∑ v : V, refPt j v
  have hC_lim : Tendsto C atTop (𝓝 L) :=
    (hLF.const_add (energy (refPt j))).sub_const (2 * Real.pi * ∑ v : V, refPt j v)
  refine ⟨φ, vStar, j, C, L, hφ, hmem, hmin, htri_u, hd_dich, hface_two, hC_lim, fun m ↦ ?_⟩
  have hshift_m := hshift (d m) (u (φ m) vStar)
  have hd_add : (fun v ↦ d m v + u (φ m) vStar) = u (φ m) := by ext v; dsimp [d]; ring
  rw [hd_add] at hshift_m
  have hluo := (cellTri j).luoSurfaceEnergy_def (w m)
  have hsum_w : (∑ v : V, w m v) = (∑ v : V, d m v) - ∑ v : V, refPt j v := by
    dsimp [w]; rw [Finset.sum_sub_distrib]
  rw [hsum_w] at hluo
  have hen_m := hw_en m
  dsimp only [C, d] at hshift_m hen_m hluo ⊢
  linarith

/-- **Kouřimská variational curvature-target realization (under standard Lean axioms)**: given a
metric family `metricAt`, a $C^1$ potential `energy` whose Fréchet derivative at `w` is
`∑ v, (metricAt w).vertexCurvature v • proj v`, a finite cover of `V → ℝ` by Penner polyhedral
cones `cell j` on which `energy` agrees up to constants with `(cellTri j).luoSurfaceEnergy
(· - refPt j)` and `cellTri j` is admissible and Delaunay, and the topological Gauss–Bonnet shift
law for `energy`, every curvature target `Kstar : V → ℝ` satisfying `∀ v, Kstar v < 2π` and
`∑ v, Kstar v = 2π χ(S)` is realized as `(metricAt u).vertexCurvature = Kstar` for some
`u : V → ℝ`. -/
theorem exists_vertexCurvature_eq_of_kourimska
    {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    {metricAt : (V → ℝ) → PolyhedralMetric S embed}
    {energy : (V → ℝ) → ℝ} {k : ℕ} {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j)))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j →
      (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt energy
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c)
    (Kstar : V → ℝ)
    (hlt : ∀ v : V, Kstar v < 2 * Real.pi)
    (hsum : ∑ v : V, Kstar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) :
    ∃ u : V → ℝ, (metricAt u).vertexCurvature = Kstar := by
  let LK : (V → ℝ) →L[ℝ] ℝ :=
    ∑ v : V, Kstar v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  have hLK_apply : ∀ u : V → ℝ, LK u = ∑ v : V, Kstar v * u v := fun u ↦ by
    simp [LK, smul_eq_mul]
  let LSum : (V → ℝ) →L[ℝ] ℝ :=
    ∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  have hLSum_apply : ∀ u : V → ℝ, LSum u = ∑ v : V, u v := fun u ↦ by
    simp [LSum]
  let Φ : (V → ℝ) → ℝ := fun u ↦ energy u - ∑ v : V, Kstar v * u v
  have hΦ_shift : ∀ (u : V → ℝ) (c : ℝ), Φ (fun v ↦ u v + c) = Φ u := fun u c ↦ by
    dsimp only [Φ]
    rw [hshift u c]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
    ring
  have hE_cont : Continuous energy :=
    continuous_iff_continuousAt.mpr fun w ↦ (hfderiv w).continuousAt
  have hΦ_cont : Continuous Φ :=
    hE_cont.sub (LK.continuous.congr fun u ↦ hLK_apply u)
  let S₀ : Set (V → ℝ) := {w : V → ℝ | ∑ v : V, w v = 0 ∧ Φ w ≤ Φ 0}
  have hS₀_closed : IsClosed S₀ := by
    have h1 : IsClosed {w : V → ℝ | ∑ v : V, w v = 0} :=
      (isClosed_singleton (x := (0 : ℝ))).preimage
        (LSum.continuous.congr fun u ↦ hLSum_apply u)
    have h2 : IsClosed {w : V → ℝ | Φ w ≤ Φ 0} :=
      isClosed_Iic.preimage hΦ_cont
    exact h1.inter h2
  have hS₀_bdd : Bornology.IsBounded S₀ := by
    by_contra hnb
    rw [isBounded_iff_forall_norm_le] at hnb
    simp only [not_exists, not_forall, not_le] at hnb
    have hseq_ex : ∀ n : ℕ, ∃ w ∈ S₀, (n : ℝ) < ‖w‖ := fun n ↦ by
      obtain ⟨w, hw, hwn⟩ := hnb (n : ℝ)
      exact ⟨w, hw, hwn⟩
    choose u hu_mem hu_norm using hseq_ex
    obtain ⟨φ, vStar, _, C, L, hφ, _, hmin, _, hd_dich, _, hC_lim, hen_eq⟩ :=
      subsequence_kourimska_energy_decomposition cellTri hcover hcone hcell hshift u
    have hΦ_eq : ∀ m : ℕ, Φ (u (φ m)) =
        C m + ∑ v : V, (2 * Real.pi - Kstar v) * (u (φ m) v - u (φ m) vStar) :=
      fun m ↦ by
        have hsum_split : ∑ v : V, Kstar v * u (φ m) v =
            2 * Real.pi * (TauCeti.eulerChar S : ℝ) * u (φ m) vStar +
              ∑ v : V, Kstar v * (u (φ m) v - u (φ m) vStar) := by
          calc ∑ v : V, Kstar v * u (φ m) v
              = ∑ v : V, (Kstar v * u (φ m) vStar +
                  Kstar v * (u (φ m) v - u (φ m) vStar)) := by
                refine Finset.sum_congr rfl fun v _ ↦ by ring
            _ = (∑ v : V, Kstar v) * u (φ m) vStar +
                  ∑ v : V, Kstar v * (u (φ m) v - u (φ m) vStar) := by
                rw [Finset.sum_add_distrib, Finset.sum_mul]
            _ = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * u (φ m) vStar +
                  ∑ v : V, Kstar v * (u (φ m) v - u (φ m) vStar) := by
                rw [hsum]
        calc Φ (u (φ m))
            = (C m + 2 * Real.pi * (u (φ m) vStar * (TauCeti.eulerChar S : ℝ) +
                  ∑ v : V, (u (φ m) v - u (φ m) vStar))) -
                (2 * Real.pi * (TauCeti.eulerChar S : ℝ) * u (φ m) vStar +
                  ∑ v : V, Kstar v * (u (φ m) v - u (φ m) vStar)) := by
              dsimp only [Φ]
              rw [hen_eq m, hsum_split]
          _ = C m + (∑ v : V, 2 * Real.pi * (u (φ m) v - u (φ m) vStar) -
                ∑ v : V, Kstar v * (u (φ m) v - u (φ m) vStar)) := by
              rw [mul_add, Finset.mul_sum]
              ring
          _ = C m + ∑ v : V, (2 * Real.pi - Kstar v) * (u (φ m) v - u (φ m) vStar) := by
              rw [← Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hdiff_conv : ∀ v : V, ∃ c : ℝ,
        Tendsto (fun m ↦ u (φ m) v - u (φ m) vStar) atTop (𝓝 c) := fun v₀ ↦ by
      rcases hd_dich v₀ with hconv | hatTop
      · exact hconv
      · exfalso
        have hpos : 0 < 2 * Real.pi - Kstar v₀ := sub_pos.mpr (hlt v₀)
        have hterm_top : Tendsto
            (fun m ↦ (2 * Real.pi - Kstar v₀) * (u (φ m) v₀ - u (φ m) vStar))
            atTop atTop :=
          hatTop.const_mul_atTop hpos
        have hsum_top : Tendsto
            (fun m ↦ ∑ v : V, (2 * Real.pi - Kstar v) * (u (φ m) v - u (φ m) vStar))
            atTop atTop := by
          refine tendsto_atTop_mono (fun m ↦ ?_) hterm_top
          exact Finset.single_le_sum (fun v _ ↦ mul_nonneg (sub_nonneg.mpr (hlt v).le)
            (sub_nonneg.mpr (hmin m v))) (Finset.mem_univ v₀)
        have hΦ_top : Tendsto (fun m ↦ Φ (u (φ m))) atTop atTop :=
          (hC_lim.add_atTop hsum_top).congr fun m ↦ (hΦ_eq m).symm
        obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp hΦ_top) (Φ 0 + 1))
        have hle : Φ (u (φ M)) ≤ Φ 0 := (hu_mem (φ M)).2
        have hge : Φ 0 + 1 ≤ Φ (u (φ M)) := hM M le_rfl
        linarith
    choose c hc using hdiff_conv
    have hvStar_lim : Tendsto (fun m ↦ u (φ m) vStar) atTop
        (𝓝 (-(∑ v : V, c v) / (Fintype.card V : ℝ))) := by
      have hcard : (Fintype.card V : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hdiff_pi : Tendsto (fun m v ↦ u (φ m) v - u (φ m) vStar) atTop (𝓝 c) :=
        tendsto_pi_nhds.mpr hc
      have hsum_lim : Tendsto (fun m ↦ ∑ v : V, (u (φ m) v - u (φ m) vStar)) atTop
          (𝓝 (∑ v : V, c v)) :=
        hLSum_apply c ▸ (LSum.continuous.continuousAt.tendsto.comp hdiff_pi).congr
          fun m ↦ hLSum_apply _
      have hv_eq : ∀ m : ℕ, u (φ m) vStar =
          -(∑ v : V, (u (φ m) v - u (φ m) vStar)) / (Fintype.card V : ℝ) := fun m ↦ by
        have hsum0 : ∑ v : V, u (φ m) v = 0 := (hu_mem (φ m)).1
        rw [Finset.sum_sub_distrib, hsum0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          zero_sub, neg_neg]
        field_simp [hcard]
      exact ((hsum_lim.neg).div_const (Fintype.card V : ℝ)).congr fun m ↦ (hv_eq m).symm
    have hu_lim : Tendsto (fun m ↦ u (φ m)) atTop
        (𝓝 (fun v ↦ -(∑ w : V, c w) / (Fintype.card V : ℝ) + c v)) := by
      rw [tendsto_pi_nhds]
      intro v
      exact (hvStar_lim.add (hc v)).congr fun m ↦ by ring
    have hnorm_lim := hu_lim.norm
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (hnorm_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one))
    let yNorm : ℝ := ‖fun v : V ↦ -(∑ w : V, c w) / (Fintype.card V : ℝ) + c v‖
    have hnorm_lt : ∀ m : ℕ, M ≤ m → ‖u (φ m)‖ < yNorm + 1 := fun m hm ↦ by
      have hm' := hM m hm
      rw [Real.dist_eq] at hm'
      linarith [(abs_lt.mp hm').2]
    obtain ⟨N, hN⟩ := exists_nat_gt (max (M : ℝ) (yNorm + 1))
    have hMN : M ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN.le
    have h1 : ‖u (φ N)‖ < yNorm + 1 := hnorm_lt N hMN
    have h2 : (N : ℝ) < ‖u (φ N)‖ :=
      lt_of_le_of_lt (Nat.cast_le.mpr (hφ.id_le N)) (hu_norm (φ N))
    have h3 : yNorm + 1 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    linarith
  have hS₀_compact : IsCompact S₀ := Metric.isCompact_of_isClosed_isBounded hS₀_closed hS₀_bdd
  have h0_mem : (0 : V → ℝ) ∈ S₀ := ⟨by simp, le_rfl⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS₀_compact.exists_isMinOn ⟨0, h0_mem⟩ hΦ_cont.continuousOn
  have hmin_univ : IsMinOn Φ Set.univ u₀ := fun w _ ↦ by
    change Φ u₀ ≤ Φ w
    let c : ℝ := (∑ v : V, w v) / (Fintype.card V : ℝ)
    have hw_eq : w = fun v ↦ zeroMeanProj w v + c := by
      ext v
      simp [zeroMeanProj_apply, c]
    have hΦw : Φ w = Φ (zeroMeanProj w) := by
      conv_lhs => rw [hw_eq]
      exact hΦ_shift (zeroMeanProj w) c
    rw [hΦw]
    by_cases hle : Φ (zeroMeanProj w) ≤ Φ 0
    · exact hu₀_min ⟨sum_zeroMeanProj w, hle⟩
    · exact le_trans hu₀_mem.2 (le_of_not_ge hle)
  have hloc : IsLocalMin Φ u₀ := hmin_univ.isLocalMin Filter.univ_mem
  have hΦ_fderiv : HasFDerivAt Φ
      ((∑ v : V, (metricAt u₀).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) - LK) u₀ := by
    refine ((hfderiv u₀).sub LK.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Φ, Pi.sub_apply]
    rw [hLK_apply u]
  have hzero := hloc.hasFDerivAt_eq_zero hΦ_fderiv
  refine ⟨u₀, ?_⟩
  classical
  ext v
  have hv := DFunLike.congr_fun hzero (Pi.single v (1 : ℝ))
  simp only [sub_apply, zero_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LK] at hv
  linarith

/-! ### Part 2: `@[megatheorem_corollary]` Corollaries of `glsw_discrete_uniformization` -/

/-- A function `Kstar : V → ℝ` is the discrete Gaussian curvature of a polyhedral metric `g'`
discrete conformal to `g` if and only if `∀ v, Kstar v < 2π` and `∑ v, Kstar v = 2π χ(S)`. -/
@[megatheorem_corollary]
theorem exists_isDiscreteConformal_vertexCurvature_iff
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (Kstar : V → ℝ) :
    (∃ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' ∧ g'.vertexCurvature = Kstar) ↔
      (∀ v : V, Kstar v < 2 * Real.pi) ∧
        ∑ v : V, Kstar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by
  constructor
  · rintro ⟨g', hconf, rfl⟩
    obtain ⟨T'⟩ := hconf.nonempty_geodesicTriangulation_iff.mp htri
    exact ⟨fun v ↦ g'.vertexCurvature_lt_two_pi v, T'.sum_vertexCurvature_eq_two_pi_mul_eulerChar⟩
  · rintro ⟨hlt, hsum⟩
    obtain ⟨metricAt, energy, k, cell, refPt, cellTri, _, hparam, _, _, _, hcover, _, _, hcone,
      _, hcell, _, _, _, _, _, hfderiv, hshift, _⟩ :=
      glsw_discrete_uniformization_variational g htri
    obtain ⟨u, hu⟩ := exists_vertexCurvature_eq_of_kourimska cellTri hcover hcone
      (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩)
      hfderiv hshift Kstar hlt hsum
    exact ⟨metricAt u, (hparam u).1, hu⟩

/-- If `g₁, g₂` are discrete conformal to `g` and have the same discrete Gaussian curvature
`g₁.vertexCurvature = g₂.vertexCurvature`, then `g₂` is marked-isometric to `g₁.scale c hc` for
some `c > 0`. -/
@[megatheorem_corollary]
theorem isMarkedIsometric_scale_of_isDiscreteConformal_vertexCurvature_eq
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Finite V] [Nonempty V] {embed : V ↪ S}
    {g g₁ g₂ : PolyhedralMetric S embed} (htri : Nonempty (GeodesicTriangulation g))
    (h₁ : IsDiscreteConformal g g₁) (h₂ : IsDiscreteConformal g g₂)
    (hK : g₁.vertexCurvature = g₂.vertexCurvature) :
    ∃ (c : ℝ) (hc : 0 < c), IsMarkedIsometric g₂ (g₁.scale c hc) := by
  cases nonempty_fintype V
  obtain ⟨metricAt, _, _, _, _, _, _, _, huniq, hscale, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hshift_uniq⟩ := glsw_discrete_uniformization_variational g htri
  obtain ⟨u₁, hiso₁, -⟩ := huniq g₁ h₁
  obtain ⟨u₂, hiso₂, -⟩ := huniq g₂ h₂
  have hK_eq : (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature := by
    ext v
    rw [← hiso₁.vertexCurvature_eq v, ← hiso₂.vertexCurvature_eq v, congrFun hK v]
  obtain ⟨t, rfl⟩ := hshift_uniq u₁ u₂ hK_eq
  refine ⟨Real.exp t, Real.exp_pos t, ?_⟩
  exact hiso₂.trans ((hscale u₁ t).trans (IsMarkedIsometric.scale hiso₁.symm (Real.exp_pos t)))

/-- Whenever `(TauCeti.eulerChar S : ℝ) < (Fintype.card V : ℝ)`, `g` is discrete conformal to a
polyhedral metric of constant vertex curvature `2π χ(S) / |V|`. -/
@[megatheorem_corollary]
theorem exists_constant_vertexCurvature_of_eulerChar_lt_card
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (hχ : (TauCeti.eulerChar S : ℝ) < (Fintype.card V : ℝ)) :
    ∃ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' ∧
      ∀ v : V, g'.vertexCurvature v =
        2 * Real.pi * (TauCeti.eulerChar S : ℝ) / (Fintype.card V : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c₀ : ℝ := 2 * Real.pi * (TauCeti.eulerChar S : ℝ) / (Fintype.card V : ℝ)
  have hlt : ∀ _ : V, c₀ < 2 * Real.pi := fun _ ↦
    (div_lt_iff₀ hcard).mpr (by nlinarith [Real.pi_pos])
  have hsum : (∑ _ : V, c₀) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c₀]
    field_simp [hcard.ne']
  obtain ⟨g', hconf, hK⟩ :=
    (exists_isDiscreteConformal_vertexCurvature_iff g htri (fun _ ↦ c₀)).mpr ⟨hlt, hsum⟩
  exact ⟨g', hconf, fun v ↦ congrFun hK v⟩

/-- When `χ(S) ≤ 0`, `g` is discrete conformal to a polyhedral metric of constant vertex curvature
`2π χ(S) / |V|`. -/
@[megatheorem_corollary]
theorem exists_constant_vertexCurvature_of_eulerChar_nonpos
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (hχ : TauCeti.eulerChar S ≤ 0) :
    ∃ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' ∧
      ∀ v : V, g'.vertexCurvature v =
        2 * Real.pi * (TauCeti.eulerChar S : ℝ) / (Fintype.card V : ℝ) :=
  exists_constant_vertexCurvature_of_eulerChar_lt_card g htri
    ((Int.cast_nonpos.mpr hχ).trans_lt (Nat.cast_pos.mpr Fintype.card_pos))

/-- When `χ(S) = 0`, `g` is discrete conformal to a polyhedral metric with vanishing discrete
Gaussian curvature at every marked vertex. -/
@[megatheorem_corollary]
theorem exists_zero_vertexCurvature_of_eulerChar_eq_zero
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Finite V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (hχ : TauCeti.eulerChar S = 0) :
    ∃ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' ∧
      ∀ v : V, g'.vertexCurvature v = 0 := by
  cases nonempty_fintype V
  obtain ⟨g', hconf, hK⟩ :=
    exists_constant_vertexCurvature_of_eulerChar_nonpos g htri (le_of_eq hχ)
  exact ⟨g', hconf, fun v ↦ by simpa [hχ] using hK v⟩

/-- On a surface with `χ(S) = 2` and at least `3` marked vertices, `g` is discrete conformal to a
polyhedral metric of constant vertex curvature `2π χ(S) / |V| = 4π / |V|`. -/
@[megatheorem_corollary]
theorem exists_constant_vertexCurvature_of_eulerChar_eq_two
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (hχ : TauCeti.eulerChar S = 2) (hcard : 3 ≤ Fintype.card V) :
    ∃ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' ∧
      ∀ v : V, g'.vertexCurvature v =
        2 * Real.pi * (TauCeti.eulerChar S : ℝ) / (Fintype.card V : ℝ) := by
  have hlt : (TauCeti.eulerChar S : ℝ) < (Fintype.card V : ℝ) := by
    rw [hχ]; exact_mod_cast (by omega : 2 < Fintype.card V)
  exact exists_constant_vertexCurvature_of_eulerChar_lt_card g htri hlt

/-- For every sequence `u : ℕ → V → ℝ` of conformal factors on a triangulable marked polyhedral
surface `(S, embed, g)`, there exist the Gu–Luo–Sun–Wu global $C^2$ convex variational potential
`energy`, finite Penner Delaunay cell decomposition `(cell, refPt, cellTri)`, strictly monotone
subsequence `φ`, minimizing vertex `vStar`, cell index `j`, and convergent remainder `C → L`
realizing the global Kouřimská asymptotic energy formula. -/
@[megatheorem_corollary]
theorem glsw_kourimska_subsequence_energy_decomposition
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (u : ℕ → V → ℝ) :
    ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed)
      (energy : (V → ℝ) → ℝ)
      (k : ℕ)
      (cell : Fin k → Set (V → ℝ))
      (refPt : Fin k → (V → ℝ))
      (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j)))
      (φ : ℕ → ℕ) (vStar : V) (j : Fin k) (C : ℕ → ℝ) (L : ℝ),
      metricAt 0 = g ∧
      ContDiff ℝ 2 energy ∧
      ConvexOn ℝ Set.univ energy ∧
      StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} energy ∧
      energy 0 = 0 ∧
      (∀ w : V → ℝ, HasFDerivAt energy
        (∑ v : V, (metricAt w).vertexCurvature v •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w) ∧
      (∀ (w : V → ℝ) (c : ℝ),
        energy (fun v ↦ w v + c) =
          energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
      StrictMono φ ∧
      (∀ m : ℕ, u (φ m) ∈ cell j) ∧
      (∀ (m : ℕ) (v : V), u (φ m) vStar ≤ u (φ m) v) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ u (φ m) v) atTop (𝓝 c)) ∨
        Tendsto (fun m ↦ u (φ m) v) atTop atTop ∨
        Tendsto (fun m ↦ u (φ m) v) atTop atBot) ∧
      (∀ v : V, (∃ c : ℝ, Tendsto (fun m ↦ u (φ m) v - u (φ m) vStar) atTop (𝓝 c)) ∨
        Tendsto (fun m ↦ u (φ m) v - u (φ m) vStar) atTop atTop) ∧
      (∀ d : (cellTri j).G.D, ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
        (∃ c₁ : ℝ, Tendsto
          (fun m ↦ u (φ m) ((cellTri j).vertEquiv (triCornerVert (cellTri j).G d i₁)) -
            u (φ m) vStar) atTop (𝓝 c₁)) ∧
        (∃ c₂ : ℝ, Tendsto
          (fun m ↦ u (φ m) ((cellTri j).vertEquiv (triCornerVert (cellTri j).G d i₂)) -
            u (φ m) vStar) atTop (𝓝 c₂))) ∧
      Tendsto C atTop (𝓝 L) ∧
      (∀ m : ℕ, energy (u (φ m)) =
        C m + 2 * Real.pi *
          (u (φ m) vStar * (TauCeti.eulerChar S : ℝ) +
            ∑ v : V, (u (φ m) v - u (φ m) vStar))) := by
  obtain ⟨metricAt, energy, k, cell, refPt, cellTri, h0, _, _, _, _, hcover, _, _, hcone, _, hcell,
    _, hc2, hconv, hsconv, he0, hfderiv, hshift, _⟩ :=
    glsw_discrete_uniformization_variational g htri
  obtain ⟨φ, vStar, j, C, L, hφ, hmem, hmin, htri_u, hd_dich, hface_two, hC, hen_eq⟩ :=
    subsequence_kourimska_energy_decomposition cellTri hcover hcone
      (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩) hshift u
  exact ⟨metricAt, energy, k, cell, refPt, cellTri, φ, vStar, j, C, L, h0, hc2, hconv, hsconv, he0,
    hfderiv, hshift, hφ, hmem, hmin, htri_u, hd_dich, hface_two, hC, hen_eq⟩

end PaperLib.DiscreteConformal

end
