module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover

/-!
# Blanchard's Entropy Pairs and Binary-Cover Criteria

This module formalizes Blanchard's (1993) topological entropy pairs for a self-map $T : X \to X$
on a topological space $X$, together with the closed reflexive symmetric entropy-pair relation,
conjugacy invariance, zero-entropy collapse on $T_{2.5}$ spaces, binary-cover entropy criteria
(upper bounds from covering word families and lower bounds from independent families), the
symmetric-cylinder characterization of entropy pairs on two-sided subshifts over discrete
alphabets, and full-shift / identity-map evaluations.

## Main declarations

- `Dynamics.IsEntropyPair`, `Dynamics.entropyPairsRel`: Blanchard's entropy pairs and the
  associated binary relation $E(T) = \Delta_X \cup \{(x, y) \mid \text{IsEntropyPair } T\; x\; y\}$.
- `Dynamics.isClosed_entropyPairsRel`, `Dynamics.isEntropyPair_homeomorph_iff`,
  `Dynamics.mem_entropyPairsRel_map_of_homeomorph`, `Dynamics.mem_entropyPairsRel_homeomorph`,
  `Dynamics.entropyPairsRel_eq_diag_of_akmEntropy_le_zero`: topological closedness, symmetry,
  reflexivity, homeomorphism/conjugacy invariance, and zero-entropy diagonal collapse.
- `Dynamics.IsCoverRefinement.dynSetCover`, `Dynamics.IsCoverRefinement.akmCoverEntropy_le`,
  `Dynamics.akmCoverEntropy_pair_mono`: refinement monotonicity for dynamical covers and binary
  complement covers.
- `Dynamics.subcoverMincard_dynSetCover_pair_le_card_words`,
  `Dynamics.akmCoverEntropy_pair_eq_zero_of_tendsto_log_div`,
  `Dynamics.akmCoverEntropy_pair_eq_zero_of_disjoint_orbits`,
  `Dynamics.mul_log_two_le_akmCoverEntropy_pair_of_independent`,
  `Dynamics.akmCoverEntropy_pair_pos_of_independent`: binary-cover subcover upper bounds,
  subexponential/disjoint-orbit vanishing, and positive-entropy lower bounds from independent sets.
- `Dynamics.symmCylinder`, `Dynamics.isClopen_symmCylinder`, `Dynamics.symmCylinder_mem_nhds`,
  `Dynamics.exists_symmCylinder_subset_of_mem_nhds`, `Dynamics.isEntropyPair_restrictShift_iff`,
  `Dynamics.isEntropyPair_top_subshift_of_ne`, `Dynamics.entropyPairsRel_top_subshift_eq_univ`:
  symmetric cylinders in $\mathbb{Z}$-subshifts, cylinder characterization of entropy pairs, and
  evaluation on full shifts.
- `Dynamics.exists_isEntropyPair_top_subshift`, `Dynamics.isEntropyPair_top_subshift_bool_const`,
  `Dynamics.entropyPairsRel_id_eq_diag`, `Dynamics.entropyPairsRel_id_bool`,
  `Dynamics.not_isEntropyPair_id_bool`: non-degenerate positive and negative witnesses.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Set
open scoped Topology

namespace Dynamics

section CoverRefinementEntropy

variable {X Y : Type*}

/-- Cover refinement passes to $n$-step dynamical covers: if $\mathcal{C} \preceq \mathcal{D}$,
then $\mathcal{C}_T^{(n)} \preceq \mathcal{D}_T^{(n)}$ for every $n \in \mathbb{N}$. -/
theorem IsCoverRefinement.dynSetCover {T : X → X} {C D : Set (Set X)}
    (hCD : IsCoverRefinement C D) (n : ℕ) :
    IsCoverRefinement (Dynamics.dynSetCover T C n) (Dynamics.dynSetCover T D n) := by
  cases n with
  | zero => exact .refl _
  | succ m =>
    rw [isCoverRefinement_iff]
    intro E hE
    obtain ⟨A, hAC, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
    choose B hBD hAB using fun k ↦ hCD (A k) (hAC k)
    refine ⟨⋂ k : Fin (m + 1), T^[(k : ℕ)] ⁻¹' B k,
      mem_dynSetCover_succ_iff.mpr ⟨B, hBD, Eq.refl _⟩, ?_⟩
    exact iInter_mono fun k ↦ preimage_mono (hAB k)

/-- If $\mathcal{C}$ refines $\mathcal{D}$, then
$\overline{H}_{\mathrm{AKM}}(T, F, \mathcal{D}) \le \overline{H}_{\mathrm{AKM}}(T, F, \mathcal{C})$.
-/
theorem IsCoverRefinement.akmCoverEntropy_le {T : X → X} {F : Set X} {C D : Set (Set X)}
    (hCD : IsCoverRefinement C D) :
    akmCoverEntropy T F D ≤ akmCoverEntropy T F C := by
  rw [akmCoverEntropy_def, akmCoverEntropy_def]
  exact expGrowthSup_monotone fun n ↦
    ENat.toENNReal_mono ((hCD.dynSetCover n).subcoverMincard_le F)

/-- Monotonicity of binary complement cover entropy: shrinking $U_1 \subseteq U_2$ and
$V_1 \subseteq V_2$ enlarges the cover $\{U_i^{\mathrm{c}}, V_i^{\mathrm{c}}\}$ and therefore
decreases its cover entropy. -/
theorem akmCoverEntropy_pair_mono {T : X → X} {F U₁ U₂ V₁ V₂ : Set X}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    akmCoverEntropy T F {U₁ᶜ, V₁ᶜ} ≤ akmCoverEntropy T F {U₂ᶜ, V₂ᶜ} := by
  have href : IsCoverRefinement {U₂ᶜ, V₂ᶜ} {U₁ᶜ, V₁ᶜ} := by
    rw [isCoverRefinement_iff]
    rintro A (rfl | rfl)
    · exact ⟨U₁ᶜ, mem_insert _ _, compl_subset_compl.mpr hU⟩
    · exact ⟨V₁ᶜ, mem_insert_of_mem _ (mem_singleton _), compl_subset_compl.mpr hV⟩
  exact href.akmCoverEntropy_le

private lemma coverPreimage_pair_compl {f : X → Y} (U V : Set Y) :
    coverPreimage f {Uᶜ, Vᶜ} = {(f ⁻¹' U)ᶜ, (f ⁻¹' V)ᶜ} := by
  ext B
  simp only [mem_coverPreimage_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Uᶜ, Or.inl rfl, rfl⟩
    · exact ⟨Vᶜ, Or.inr rfl, rfl⟩

end CoverRefinementEntropy

section EntropyPairsBasic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Blanchard's entropy pair predicate: $(x, y)$ is an entropy pair for $T : X \to X$ if $x \neq y$
and every pair of disjoint closed neighborhoods $U \in \mathcal{N}(x)$, $V \in \mathcal{N}(y)$ has
strictly positive open-cover entropy $\overline{H}_{\mathrm{AKM}}(T, X, \{U^{\mathrm{c}},
V^{\mathrm{c}}\}) > 0$. -/
def IsEntropyPair (T : X → X) (x y : X) : Prop :=
  x ≠ y ∧ ∀ U V : Set X, IsClosed U → IsClosed V → U ∈ 𝓝 x → V ∈ 𝓝 y → Disjoint U V →
    0 < akmCoverEntropy T Set.univ {Uᶜ, Vᶜ}

/-- Definitional unfolding of `IsEntropyPair`. -/
theorem isEntropyPair_def (T : X → X) (x y : X) :
    IsEntropyPair T x y =
      (x ≠ y ∧ ∀ U V : Set X, IsClosed U → IsClosed V → U ∈ 𝓝 x → V ∈ 𝓝 y → Disjoint U V →
        0 < akmCoverEntropy T Set.univ {Uᶜ, Vᶜ}) := rfl

/-- Characterization of Blanchard's entropy pairs `IsEntropyPair T x y`. -/
@[simp, grind =]
theorem isEntropyPair_iff {T : X → X} {x y : X} :
    IsEntropyPair T x y ↔
      x ≠ y ∧ ∀ U V : Set X, IsClosed U → IsClosed V → U ∈ 𝓝 x → V ∈ 𝓝 y → Disjoint U V →
        0 < akmCoverEntropy T Set.univ {Uᶜ, Vᶜ} := Iff.rfl

/-- Any entropy pair consists of two distinct points. -/
theorem IsEntropyPair.ne {T : X → X} {x y : X} (h : IsEntropyPair T x y) : x ≠ y := h.1

/-- Symmetry of `IsEntropyPair`: if $(x, y)$ is an entropy pair for $T$, then so is $(y, x)$. -/
theorem IsEntropyPair.symm {T : X → X} {x y : X} (h : IsEntropyPair T x y) :
    IsEntropyPair T y x := by
  refine ⟨h.1.symm, fun U V hU hV hUy hVx hUV ↦ ?_⟩
  rw [Set.pair_comm]
  exact h.2 V U hV hU hVx hUy hUV.symm

/-- Commutativity of `IsEntropyPair T x y`. -/
theorem isEntropyPair_comm {T : X → X} {x y : X} :
    IsEntropyPair T x y ↔ IsEntropyPair T y x :=
  ⟨IsEntropyPair.symm, IsEntropyPair.symm⟩

/-- Blanchard's entropy-pair relation $E(T) \subseteq X \times X$, defined as the union of the
diagonal $\Delta_X$ and the set of entropy pairs of $T$. -/
def entropyPairsRel (T : X → X) : Set (X × X) :=
  {p | p.1 = p.2 ∨ IsEntropyPair T p.1 p.2}

/-- Definitional unfolding of `entropyPairsRel`. -/
theorem entropyPairsRel_def (T : X → X) :
    entropyPairsRel T = {p | p.1 = p.2 ∨ IsEntropyPair T p.1 p.2} := rfl

/-- Membership characterization for `entropyPairsRel T`. -/
@[simp, grind =]
theorem mem_entropyPairsRel_iff {T : X → X} {p : X × X} :
    p ∈ entropyPairsRel T ↔ p.1 = p.2 ∨ IsEntropyPair T p.1 p.2 := Iff.rfl

/-- Reflexivity of `entropyPairsRel`: every diagonal pair $(x, x)$ belongs to `entropyPairsRel T`.
-/
theorem mem_entropyPairsRel_self (T : X → X) (x : X) : (x, x) ∈ entropyPairsRel T :=
  Or.inl rfl

/-- Symmetry of `entropyPairsRel`: $(y, x) \in E(T)$ if and only if $(x, y) \in E(T)$. -/
theorem mem_entropyPairsRel_swap {T : X → X} {x y : X} :
    (y, x) ∈ entropyPairsRel T ↔ (x, y) ∈ entropyPairsRel T := by
  simp only [mem_entropyPairsRel_iff, eq_comm, isEntropyPair_comm]

/-- For every self-map $T : X \to X$ on an arbitrary topological space $X$, the entropy-pair
relation `entropyPairsRel T` is closed in $X \times X$. -/
theorem isClosed_entropyPairsRel (T : X → X) : IsClosed (entropyPairsRel T) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hp
  rw [mem_compl_iff, mem_entropyPairsRel_iff] at hp
  push Not at hp
  obtain ⟨hxy, hnot⟩ := hp
  rw [isEntropyPair_iff] at hnot
  push Not at hnot
  obtain ⟨U, V, hU, hV, hUx, hVy, hUV, hle⟩ := hnot hxy
  have hprod : interior U ×ˢ interior V ∈ 𝓝 (x, y) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod (interior_mem_nhds.mpr hUx) (interior_mem_nhds.mpr hVy)
  refine Filter.mem_of_superset hprod ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩ hab
  rw [mem_entropyPairsRel_iff] at hab
  rcases hab with heq | hent
  · dsimp only at heq ha hb
    exact Set.disjoint_left.mp hUV (interior_subset ha) (heq ▸ interior_subset hb)
  · have hUa : U ∈ 𝓝 a := mem_of_superset (isOpen_interior.mem_nhds ha) interior_subset
    have hVb : V ∈ 𝓝 b := mem_of_superset (isOpen_interior.mem_nhds hb) interior_subset
    exact not_lt_of_ge hle (hent.2 U V hU hV hUa hVb hUV)

/-- Topological conjugacy preservation of entropy pairs along a homeomorphism
$\varphi : X \simeq_t Y$ satisfying $\varphi \circ T = S \circ \varphi$. -/
theorem IsEntropyPair.map_homeomorph {T : X → X} {S : Y → Y} (φ : X ≃ₜ Y)
    (hconj : Semiconj φ T S) {x y : X} (h : IsEntropyPair T x y) :
    IsEntropyPair S (φ x) (φ y) := by
  refine ⟨φ.injective.ne h.1, fun U V hU hV hUx hVy hUV ↦ ?_⟩
  have hU' : IsClosed (φ ⁻¹' U) := hU.preimage φ.continuous
  have hV' : IsClosed (φ ⁻¹' V) := hV.preimage φ.continuous
  have hUx' : φ ⁻¹' U ∈ 𝓝 x := φ.continuous.continuousAt.preimage_mem_nhds hUx
  have hVy' : φ ⁻¹' V ∈ 𝓝 y := φ.continuous.continuousAt.preimage_mem_nhds hVy
  have hUV' : Disjoint (φ ⁻¹' U) (φ ⁻¹' V) := hUV.preimage φ
  have hpos := h.2 (φ ⁻¹' U) (φ ⁻¹' V) hU' hV' hUx' hVy' hUV'
  have hent := akmCoverEntropy_coverPreimage_of_semiconj hconj Set.univ {Uᶜ, Vᶜ}
  rw [coverPreimage_pair_compl, Set.image_univ, φ.surjective.range_eq] at hent
  rwa [hent] at hpos

/-- Topological conjugacy invariance of entropy pairs along a homeomorphism $\varphi : X \simeq_t Y$
satisfying $\varphi \circ T = S \circ \varphi$. -/
theorem isEntropyPair_homeomorph_iff {T : X → X} {S : Y → Y} (φ : X ≃ₜ Y)
    (hconj : Semiconj φ T S) {x y : X} :
    IsEntropyPair S (φ x) (φ y) ↔ IsEntropyPair T x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_homeomorph φ hconj⟩
  have hconj_symm : Semiconj φ.symm S T := fun z ↦
    φ.injective <| by rw [φ.apply_symm_apply, hconj.eq (φ.symm z), φ.apply_symm_apply]
  simpa only [Homeomorph.symm_apply_apply] using h.map_homeomorph φ.symm hconj_symm

/-- Forward invariance of entropy pairs under a self-homeomorphism $e : X \simeq_t X$ commuting
with $T$. -/
theorem IsEntropyPair.map_of_homeomorph {T : X → X} (e : X ≃ₜ X) (hcomm : Semiconj e T T)
    {x y : X} (h : IsEntropyPair T x y) : IsEntropyPair T (e x) (e y) :=
  h.map_homeomorph e hcomm

/-- Invariance of `entropyPairsRel T` under a self-homeomorphism $e : X \simeq_t X$ commuting
with $T$. -/
theorem mem_entropyPairsRel_map_of_homeomorph {T : X → X} (e : X ≃ₜ X) (hcomm : Semiconj e T T)
    (x y : X) : (e x, e y) ∈ entropyPairsRel T ↔ (x, y) ∈ entropyPairsRel T := by
  simp only [mem_entropyPairsRel_iff, e.injective.eq_iff, isEntropyPair_homeomorph_iff e hcomm]

/-- A homeomorphism $T : X \simeq_t X$ preserves its own entropy-pair relation:
$(T x, T y) \in E(T)$ if and only if $(x, y) \in E(T)$. -/
theorem mem_entropyPairsRel_homeomorph (T : X ≃ₜ X) (x y : X) :
    (T x, T y) ∈ entropyPairsRel T ↔ (x, y) ∈ entropyPairsRel T :=
  mem_entropyPairsRel_map_of_homeomorph T (fun _ ↦ rfl) x y

/-- On a $T_{2.5}$ (Urysohn) space (in particular any $T_3$, metric, discrete, or compact Hausdorff
space), if $h_{\mathrm{AKM}}(T, X) \le 0$ then $T$ has no entropy pairs. -/
theorem not_isEntropyPair_of_akmEntropy_le_zero [T25Space X] {T : X → X}
    (h0 : akmEntropy T Set.univ ≤ 0) (x y : X) : ¬ IsEntropyPair T x y := by
  intro hent
  obtain ⟨s, hs, t, ht, hdisj⟩ := exists_nhds_disjoint_closure hent.1
  have hcov : IsOpenCover Set.univ {(closure s)ᶜ, (closure t)ᶜ} := by
    rw [isOpenCover_iff]
    refine ⟨?_, fun z _ ↦ ?_⟩
    · rintro A (rfl | rfl)
      · exact isClosed_closure.isOpen_compl
      · exact isClosed_closure.isOpen_compl
    · by_cases hzs : z ∈ closure s
      · exact mem_sUnion.mpr ⟨(closure t)ᶜ, by simp, Set.disjoint_left.mp hdisj hzs⟩
      · exact mem_sUnion.mpr ⟨(closure s)ᶜ, by simp, hzs⟩
  have hle : akmCoverEntropy T Set.univ {(closure s)ᶜ, (closure t)ᶜ} ≤ akmEntropy T Set.univ := by
    rw [akmEntropy_def]
    exact le_iSup₂ (f := fun (U : Set (Set X)) (_ : IsOpenCover Set.univ U) ↦
      akmCoverEntropy T Set.univ U) {(closure s)ᶜ, (closure t)ᶜ} hcov
  have hpos := hent.2 (closure s) (closure t) isClosed_closure isClosed_closure
    (mem_of_superset hs subset_closure) (mem_of_superset ht subset_closure) hdisj
  exact not_lt_of_ge (hle.trans h0) hpos

/-- On a $T_{2.5}$ (Urysohn) space, if $h_{\mathrm{AKM}}(T, X) \le 0$ then `entropyPairsRel T`
collapses to the diagonal $\{(x, y) \mid x = y\}$. -/
theorem entropyPairsRel_eq_diag_of_akmEntropy_le_zero [T25Space X] {T : X → X}
    (h0 : akmEntropy T Set.univ ≤ 0) :
    entropyPairsRel T = {p : X × X | p.1 = p.2} := by
  ext ⟨x, y⟩
  simp only [mem_entropyPairsRel_iff, mem_ofPred_eq,
    not_isEntropyPair_of_akmEntropy_le_zero h0 x y, or_false]

end EntropyPairsBasic

section BinaryCoverCriteria

variable {X : Type*}

/-- Upper bound on the minimal subcover cardinality of the $m$-step dynamical cover of
$\{U^{\mathrm{c}}, V^{\mathrm{c}}\}$ by a finite family $W \subseteq \{\mathrm{false},
\mathrm{true}\}^m$ of coding words. -/
theorem subcoverMincard_dynSetCover_pair_le_card_words {T : X → X} {U V : Set X} {m : ℕ}
    (W : Finset (Fin m → Bool))
    (hW : ∀ x : X, ∃ w ∈ W, ∀ t : Fin m,
      (w t = false → T^[(t : ℕ)] x ∉ U) ∧ (w t = true → T^[(t : ℕ)] x ∉ V)) :
    subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} m) ≤ (W.card : ℕ∞) := by
  classical
  cases m with
  | zero =>
    rcases isEmpty_or_nonempty X with hX | hne
    · rw [Set.univ_eq_empty_iff.mpr hX, subcoverMincard_empty]
      exact bot_le
    · obtain ⟨x⟩ := hne
      obtain ⟨w, hwW, _⟩ := hW x
      rw [subcoverMincard_dynSetCover_zero T ⟨x, mem_univ x⟩]
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨w, hwW⟩)
  | succ n =>
    let cell : (Fin (n + 1) → Bool) → Set X := fun w ↦
      ⋂ t : Fin (n + 1), T^[(t : ℕ)] ⁻¹' (if w t then Vᶜ else Uᶜ)
    let G : Finset (Set X) := W.image cell
    have hG_sub : (G : Set (Set X)) ⊆ dynSetCover T {Uᶜ, Vᶜ} (n + 1) := by
      intro E hE
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hE) with ⟨w, _, rfl⟩
      refine mem_dynSetCover_succ_iff.mpr
        ⟨fun t ↦ if w t then Vᶜ else Uᶜ, fun t ↦ ?_, rfl⟩
      cases hw : w t <;> simp [hw]
    have hG_cov : Set.univ ⊆ ⋃ E ∈ G, E := by
      intro x _
      obtain ⟨w, hwW, hwx⟩ := hW x
      refine mem_iUnion₂.mpr ⟨cell w, Finset.mem_image_of_mem cell hwW, ?_⟩
      simp only [cell, mem_iInter, mem_preimage]
      intro t
      cases hw : w t
      · simpa using (hwx t).1 hw
      · simpa using (hwx t).2 hw
    exact (subcoverMincard_le_card hG_sub hG_cov).trans
      (WithTop.coe_le_coe.mpr Finset.card_image_le)

/-- Subexponential subcover growth forces nonpositive binary-cover entropy: if
$N(X, \{U^{\mathrm{c}}, V^{\mathrm{c}}\}_T^{(m)}) \le f(m)$ for all $m \ge 1$ and
$\frac{1}{m} \log f(m) \to 0$, then $\overline{H}_{\mathrm{AKM}}(T, X, \{U^{\mathrm{c}},
V^{\mathrm{c}}\}) \le 0$. -/
theorem akmCoverEntropy_pair_eq_zero_of_tendsto_log_div {T : X → X} {U V : Set X}
    (f : ℕ → ℕ)
    (hcard : ∀ m ≥ 1, subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} m) ≤ (f m : ℕ∞))
    (hf : Tendsto (fun m : ℕ ↦ Real.log (f m : ℝ) / (m : ℝ)) atTop (𝓝 0)) :
    akmCoverEntropy T Set.univ {Uᶜ, Vᶜ} ≤ 0 := by
  rw [akmCoverEntropy_def, expGrowthSup]
  have htend : Tendsto (fun m : ℕ ↦ ((Real.log (f m : ℝ) / (m : ℝ) : ℝ) : EReal)) atTop (𝓝 0) :=
    EReal.tendsto_coe.mpr hf
  have hle : ∀ᶠ m : ℕ in atTop,
      ENNReal.log (subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} m)).toENNReal / (m : EReal) ≤
        ((Real.log (f m : ℝ) / (m : ℝ) : ℝ) : EReal) := by
    refine eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
    have hm_nonneg : (0 : EReal) ≤ (m : EReal) := Nat.cast_nonneg' m
    have h1 : ENNReal.log (subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} m)).toENNReal /
          (m : EReal) ≤
        ENNReal.log (f m : ℝ≥0∞) / (m : EReal) := by
      refine monotone_div_right_of_nonneg hm_nonneg ?_
      have hto : (subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} m)).toENNReal ≤ (f m : ℝ≥0∞) :=
        (ENat.toENNReal_mono (hcard m hm)).trans_eq (ENat.toENNReal_coe (f m))
      exact ENNReal.log_monotone hto
    refine h1.trans ?_
    rcases eq_or_ne (f m) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Nat.cast_zero, ENNReal.log_zero, Real.log_zero, _root_.zero_div]
      exact (monotone_div_right_of_nonneg hm_nonneg bot_le).trans_eq EReal.zero_div
    · have hf_pos : (0 : ℝ) < (f m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos hf_pos, EReal.coe_div]
      rfl
  calc limsup (fun m : ℕ ↦
          ENNReal.log (subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} m)).toENNReal /
            (m : EReal)) atTop
      ≤ limsup (fun m : ℕ ↦ ((Real.log (f m : ℝ) / (m : ℝ) : ℝ) : EReal)) atTop :=
        limsup_le_limsup hle
    _ = 0 := htend.limsup_eq

/-- Disjoint-orbit criterion: if no orbit visits both $U$ and $V$, then
$\overline{H}_{\mathrm{AKM}}(T, X, \{U^{\mathrm{c}}, V^{\mathrm{c}}\}) \le 0$. -/
theorem akmCoverEntropy_pair_eq_zero_of_disjoint_orbits {T : X → X} {U V : Set X}
    (h : ∀ x : X, (∀ k : ℕ, T^[k] x ∉ U) ∨ (∀ k : ℕ, T^[k] x ∉ V)) :
    akmCoverEntropy T Set.univ {Uᶜ, Vᶜ} ≤ 0 := by
  refine akmCoverEntropy_pair_eq_zero_of_tendsto_log_div (fun _ ↦ 2) (fun m _ ↦ ?_) ?_
  · let W : Finset (Fin m → Bool) := {fun _ ↦ false, fun _ ↦ true}
    have hW : ∀ x : X, ∃ w ∈ W, ∀ t : Fin m,
        (w t = false → T^[(t : ℕ)] x ∉ U) ∧ (w t = true → T^[(t : ℕ)] x ∉ V) := fun x ↦ by
      rcases h x with hxU | hxV
      · exact ⟨fun _ ↦ false, Finset.mem_insert_self _ _,
          fun t ↦ ⟨fun _ ↦ hxU t.1, fun hft ↦ Bool.noConfusion hft⟩⟩
      · exact ⟨fun _ ↦ true, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          fun t ↦ ⟨fun htf ↦ Bool.noConfusion htf, fun _ ↦ hxV t.1⟩⟩
    exact (subcoverMincard_dynSetCover_pair_le_card_words W hW).trans
      (WithTop.coe_le_coe.mpr (Finset.card_le_two))
  · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Quantitative positive-entropy lower bound from independent families: if for each $k$ there exist
$d(k) \ge c \, N(k)$ times in $\{0, \dots, N(k)-1\}$ (with $N(k) \to \infty$ and $N(k) > 0$) on
which all $2^{d(k)}$ sign patterns into $(U, V)$ are realized by orbits of $T$, then
$c \log 2 \le \overline{H}_{\mathrm{AKM}}(T, X, \{U^{\mathrm{c}}, V^{\mathrm{c}}\})$. -/
theorem mul_log_two_le_akmCoverEntropy_pair_of_independent {T : X → X} {U V : Set X}
    {c : ℝ} {N d : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hNpos : ∀ k, 0 < N k)
    (hd : ∀ k, c * (N k : ℝ) ≤ (d k : ℝ))
    (hind : ∀ k, ∃ (pos : Fin (d k) → Fin (N k)) (y : (Fin (d k) → Bool) → X),
      ∀ g j, (g j = false → T^[(pos j : ℕ)] (y g) ∈ U) ∧
        (g j = true → T^[(pos j : ℕ)] (y g) ∈ V)) :
    ((c * Real.log 2 : ℝ) : EReal) ≤ akmCoverEntropy T Set.univ {Uᶜ, Vᶜ} := by
  classical
  have hsub_ge : ∀ k, ((2 ^ d k : ℕ) : ℕ∞) ≤
      subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} (N k)) := fun k ↦ by
    obtain ⟨pos, y, hy⟩ := hind k
    have hm : N k = (N k - 1) + 1 := (Nat.sub_add_cancel (hNpos k)).symm
    rw [subcoverMincard_def]
    refine le_iInf fun G ↦ le_iInf fun hG_sub ↦ le_iInf fun hG_cov ↦ ?_
    have hex : ∀ g : Fin (d k) → Bool, ∃ E, E ∈ G ∧ y g ∈ E := fun g ↦ by
      obtain ⟨E, hEG, hyE⟩ := mem_iUnion₂.mp (hG_cov (mem_univ (y g)))
      exact ⟨E, hEG, hyE⟩
    choose φ hφG hφmem using hex
    have hinj : Function.Injective φ := by
      intro g₁ g₂ hφeq
      by_contra hne
      have hdiff : ∃ j : Fin (d k), g₁ j ≠ g₂ j := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨j, hj⟩ := hdiff
      have hE_mem : φ g₁ ∈ dynSetCover T {Uᶜ, Vᶜ} ((N k - 1) + 1) := by
        rw [← hm]; exact hG_sub (hφG g₁)
      obtain ⟨A, hA, hE_eq⟩ := mem_dynSetCover_succ_iff.mp hE_mem
      let t : Fin ((N k - 1) + 1) := ⟨(pos j : ℕ), by rw [← hm]; exact (pos j).2⟩
      have h1 : T^[(pos j : ℕ)] (y g₁) ∈ A t := by
        have hm1 : y g₁ ∈ ⋂ s : Fin ((N k - 1) + 1), T^[(s : ℕ)] ⁻¹' A s := hE_eq ▸ hφmem g₁
        exact (mem_iInter.mp hm1) t
      have h2 : T^[(pos j : ℕ)] (y g₂) ∈ A t := by
        have hm2 : y g₂ ∈ ⋂ s : Fin ((N k - 1) + 1), T^[(s : ℕ)] ⁻¹' A s :=
          hE_eq ▸ (hφeq ▸ hφmem g₂)
        exact (mem_iInter.mp hm2) t
      rcases hA t with hAt | hAt
      · rw [hAt] at h1 h2
        cases hg1 : g₁ j <;> cases hg2 : g₂ j
        · exact hj (hg1.trans hg2.symm)
        · exact h1 ((hy g₁ j).1 hg1)
        · exact h2 ((hy g₂ j).1 hg2)
        · exact hj (hg1.trans hg2.symm)
      · rw [hAt] at h1 h2
        cases hg1 : g₁ j <;> cases hg2 : g₂ j
        · exact hj (hg1.trans hg2.symm)
        · exact h2 ((hy g₂ j).2 hg2)
        · exact h1 ((hy g₁ j).2 hg1)
        · exact hj (hg1.trans hg2.symm)
    have hcard : Fintype.card (Fin (d k) → Bool) ≤ G.card := by
      have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (d k) → Bool)))
        φ (fun g _ ↦ Finset.mem_coe.mpr (hφG g)) (fun g₁ _ g₂ _ h ↦ hinj h)
      simpa using hle
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
    exact WithTop.coe_le_coe.mpr hcard
  have hfreq : ∃ᶠ n : ℕ in atTop,
      ((c * Real.log 2 : ℝ) : EReal) ≤
        ENNReal.log (subcoverMincard Set.univ (dynSetCover T {Uᶜ, Vᶜ} n)).toENNReal /
          (n : EReal) := by
    rw [Filter.frequently_atTop]
    intro n₀
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hN n₀).exists
    refine ⟨N k, hk, ?_⟩
    have hN_pos_r : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hNpos k)
    have hpow_pos : (0 : ℝ) < ((2 ^ d k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos (d k))
    have hreal : c * Real.log 2 ≤ Real.log ((2 ^ d k : ℕ) : ℝ) / (N k : ℝ) := by
      rw [le_div_iff₀ hN_pos_r, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc c * Real.log 2 * (N k : ℝ)
          = (c * (N k : ℝ)) * Real.log 2 := by ring
        _ ≤ (d k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right (hd k) hlog2
    have hcoe : ((c * Real.log 2 : ℝ) : EReal) ≤
        ENNReal.log ((2 ^ d k : ℕ) : ℝ≥0∞) / (N k : EReal) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos hpow_pos,
        show ((N k : ℕ) : EReal) = ((N k : ℝ) : EReal) from rfl, ← EReal.coe_div]
      exact EReal.coe_le_coe hreal
    refine hcoe.trans ?_
    refine monotone_div_right_of_nonneg (Nat.cast_nonneg' (N k)) ?_
    refine ENNReal.log_monotone ?_
    exact (ENat.toENNReal_coe (2 ^ d k)).symm.trans_le (ENat.toENNReal_mono (hsub_ge k))
  rw [akmCoverEntropy_def, expGrowthSup]
  exact Filter.le_limsup_of_frequently_le hfreq

/-- Positive binary-cover entropy from independent families: if $c > 0$ and for each $k$ there
exist $d(k) \ge c \, N(k)$ times in $\{0, \dots, N(k)-1\}$ (with $N(k) \to \infty$, $N(k) > 0$)
realizing all $2^{d(k)}$ sign patterns into $(U, V)$, then
$0 < \overline{H}_{\mathrm{AKM}}(T, X, \{U^{\mathrm{c}}, V^{\mathrm{c}}\})$. -/
theorem akmCoverEntropy_pair_pos_of_independent {T : X → X} {U V : Set X}
    {c : ℝ} (hc : 0 < c) {N d : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hNpos : ∀ k, 0 < N k)
    (hd : ∀ k, c * (N k : ℝ) ≤ (d k : ℝ))
    (hind : ∀ k, ∃ (pos : Fin (d k) → Fin (N k)) (y : (Fin (d k) → Bool) → X),
      ∀ g j, (g j = false → T^[(pos j : ℕ)] (y g) ∈ U) ∧
        (g j = true → T^[(pos j : ℕ)] (y g) ∈ V)) :
    0 < akmCoverEntropy T Set.univ {Uᶜ, Vᶜ} := by
  have hpos : (0 : ℝ) < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  exact (EReal.coe_lt_coe_iff.mpr hpos).trans_le
    (mul_log_two_le_akmCoverEntropy_pair_of_independent hN hNpos hd hind)

end BinaryCoverCriteria

section SubshiftEntropyPairs

variable {A : Type*} [TopologicalSpace A]

/-- The symmetric cylinder of radius $k \in \mathbb{N}$ around a configuration $x$ inside a
two-sided subshift $X \subseteq A^{\mathbb{Z}}$, consisting of all $y \in X$ agreeing with $x$ on
$\{-k, \dots, k\}$. -/
def symmCylinder (X : SymbolicDynamics.FullShift.Subshift A ℤ) (k : ℕ) (x : X) : Set X :=
  Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder (Finset.Icc (-(k : ℤ)) k) x.1

/-- Definitional unfolding of `symmCylinder`. -/
theorem symmCylinder_def (X : SymbolicDynamics.FullShift.Subshift A ℤ) (k : ℕ) (x : X) :
    symmCylinder X k x =
      Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder (Finset.Icc (-(k : ℤ)) k) x.1 := rfl

/-- Membership characterization for `symmCylinder X k x`. -/
@[simp, grind =]
theorem mem_symmCylinder_iff {X : SymbolicDynamics.FullShift.Subshift A ℤ} {k : ℕ} {x y : X} :
    y ∈ symmCylinder X k x ↔ ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ (k : ℤ) → y.1 i = x.1 i := by
  simp only [symmCylinder, mem_preimage, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_Icc,
    and_imp]

/-- Every configuration belongs to its own symmetric cylinder. -/
theorem mem_symmCylinder_self (X : SymbolicDynamics.FullShift.Subshift A ℤ) (k : ℕ) (x : X) :
    x ∈ symmCylinder X k x :=
  mem_symmCylinder_iff.mpr fun _ _ _ ↦ rfl

/-- Symmetric cylinders shrink as the radius increases: if $k \le m$, then
`symmCylinder X m x ⊆ symmCylinder X k x`. -/
theorem symmCylinder_antitone (X : SymbolicDynamics.FullShift.Subshift A ℤ) (x : X) {k m : ℕ}
    (hkm : k ≤ m) : symmCylinder X m x ⊆ symmCylinder X k x := fun _ hy ↦
  mem_symmCylinder_iff.mpr fun i hlo hhi ↦
    mem_symmCylinder_iff.mp hy i (by omega) (by omega)

/-- Over a discrete alphabet, every symmetric cylinder in a $\mathbb{Z}$-subshift is clopen. -/
theorem isClopen_symmCylinder [DiscreteTopology A] (X : SymbolicDynamics.FullShift.Subshift A ℤ)
    (k : ℕ) (x : X) : IsClopen (symmCylinder X k x) :=
  ⟨(SymbolicDynamics.FullShift.isClosed_cylinder _ _).preimage continuous_subtype_val,
    (SymbolicDynamics.FullShift.isOpen_cylinder _ _).preimage continuous_subtype_val⟩

/-- Over a discrete alphabet, every symmetric cylinder `symmCylinder X k x` is a neighborhood of
$x$ in $X$. -/
theorem symmCylinder_mem_nhds [DiscreteTopology A] (X : SymbolicDynamics.FullShift.Subshift A ℤ)
    (k : ℕ) (x : X) : symmCylinder X k x ∈ 𝓝 x :=
  (isClopen_symmCylinder X k x).isOpen.mem_nhds (mem_symmCylinder_self X k x)

/-- Every neighborhood $U \in \mathcal{N}(x)$ in a $\mathbb{Z}$-subshift contains
`symmCylinder X k x` for some $k \in \mathbb{N}$. -/
theorem exists_symmCylinder_subset_of_mem_nhds
    (X : SymbolicDynamics.FullShift.Subshift A ℤ) {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ k : ℕ, symmCylinder X k x ⊆ U := by
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hVx, hVU⟩ := hU
  obtain ⟨W, hWV, hWopen, hxW⟩ := mem_nhds_iff.mp hVx
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hWopen x.1 hxW
  refine ⟨I.sup Int.natAbs, fun y hy ↦ hVU (hWV (hpi fun i hi ↦ ?_))⟩
  have hiI : i ∈ I := Finset.mem_coe.mp hi
  have hle : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hiI
  have hyi : y.1 i = x.1 i := mem_symmCylinder_iff.mp hy i (by omega) (by omega)
  rw [hyi]
  exact (hu i hiI).2

/-- Symmetric-cylinder characterization of entropy pairs on a $\mathbb{Z}$-subshift over a discrete
alphabet: $(x, y)$ is an entropy pair for $X.\mathrm{restrictShift}\; 1$ if and only if $x \neq y$
and every radius $k \in \mathbb{N}$ separating `symmCylinder X k x` from `symmCylinder X k y` has
strictly positive binary-cover entropy. -/
theorem isEntropyPair_restrictShift_iff [DiscreteTopology A]
    (X : SymbolicDynamics.FullShift.Subshift A ℤ) (x y : X) :
    IsEntropyPair (X.restrictShift 1) x y ↔
      x ≠ y ∧ ∀ k : ℕ, Disjoint (symmCylinder X k x) (symmCylinder X k y) →
        0 < akmCoverEntropy (X.restrictShift 1) Set.univ
          {(symmCylinder X k x)ᶜ, (symmCylinder X k y)ᶜ} := by
  refine ⟨fun h ↦ ⟨h.1, fun k hdisj ↦ h.2 _ _ (isClopen_symmCylinder X k x).isClosed
    (isClopen_symmCylinder X k y).isClosed (symmCylinder_mem_nhds X k x)
    (symmCylinder_mem_nhds X k y) hdisj⟩, fun ⟨hxy, hcyl⟩ ↦ ⟨hxy, fun U V _ _ hUx hVy hUV ↦ ?_⟩⟩
  obtain ⟨k₁, hk₁⟩ := exists_symmCylinder_subset_of_mem_nhds X hUx
  obtain ⟨k₂, hk₂⟩ := exists_symmCylinder_subset_of_mem_nhds X hVy
  let k : ℕ := max k₁ k₂
  have hsubU : symmCylinder X k x ⊆ U :=
    (symmCylinder_antitone X x (le_max_left k₁ k₂)).trans hk₁
  have hsubV : symmCylinder X k y ⊆ V :=
    (symmCylinder_antitone X y (le_max_right k₁ k₂)).trans hk₂
  have hdisj : Disjoint (symmCylinder X k x) (symmCylinder X k y) := hUV.mono hsubU hsubV
  exact (hcyl k hdisj).trans_le (akmCoverEntropy_pair_mono hsubU hsubV)

private lemma coe_restrictShift_one_iterate (X : SymbolicDynamics.FullShift.Subshift A ℤ)
    (m : ℕ) (x : X) (i : ℤ) :
    (((X.restrictShift 1)^[m] x : X) : ℤ → A) i = x.1 ((m : ℤ) + i) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', SymbolicDynamics.FullShift.Subshift.coe_restrictShift,
      SymbolicDynamics.FullShift.shift_apply, ih]
    exact congrArg x.1 (by push_cast; ring)

/-- In the two-sided full shift over a discrete alphabet $A$, every pair of distinct configurations
is an entropy pair for the unit shift. -/
theorem isEntropyPair_top_subshift_of_ne [DiscreteTopology A]
    {x y : (⊤ : SymbolicDynamics.FullShift.Subshift A ℤ)} (hxy : x ≠ y) :
    IsEntropyPair ((⊤ : SymbolicDynamics.FullShift.Subshift A ℤ).restrictShift 1) x y := by
  rw [isEntropyPair_restrictShift_iff]
  refine ⟨hxy, fun k _ ↦ ?_⟩
  let L : ℕ := 2 * k + 1
  have hLpos : 0 < L := Nat.succ_pos _
  let N : ℕ → ℕ := fun n ↦ (n + 1) * L
  let d : ℕ → ℕ := fun n ↦ n + 1
  have hN : Tendsto N atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
      dsimp only [N]
      nlinarith⟩
  have hNpos : ∀ n, 0 < N n := fun n ↦ Nat.mul_pos (Nat.succ_pos n) hLpos
  have hc : (0 : ℝ) < (1 : ℝ) / (L : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hLpos)
  have hd : ∀ n, ((1 : ℝ) / (L : ℝ)) * (N n : ℝ) ≤ (d n : ℝ) := fun n ↦ by
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
    dsimp only [N, d]
    rw [Nat.cast_mul, one_div, inv_mul_eq_div, mul_div_cancel_right₀ _ hLne]
  refine akmCoverEntropy_pair_pos_of_independent hc hN hNpos hd fun n ↦ ?_
  let pos : Fin (d n) → Fin (N n) := fun j ↦
    ⟨j.1 * L, Nat.mul_lt_mul_of_pos_right j.2 hLpos⟩
  let cfg : (Fin (d n) → Bool) → (ℤ → A) := fun g z ↦
    let u : ℤ := z + (k : ℤ)
    if hu : 0 ≤ u ∧ u < (N n : ℤ) then
      have hj : u.toNat / L < d n := by
        rw [Nat.div_lt_iff_lt_mul hLpos]
        have hu_lt : u.toNat < N n := by omega
        exact hu_lt
      let r : ℕ := u.toNat % L
      if g ⟨u.toNat / L, hj⟩ = false then x.1 ((r : ℤ) - (k : ℤ))
      else y.1 ((r : ℤ) - (k : ℤ))
    else x.1 0
  refine ⟨pos, fun g ↦ ⟨cfg g, SymbolicDynamics.FullShift.Subshift.mem_top _⟩, fun g j ↦ ?_⟩
  have hval : ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ (k : ℤ) →
      cfg g (((pos j : ℕ) : ℤ) + i) = if g j = false then x.1 i else y.1 i := fun i hlo hhi ↦ by
    let u : ℤ := ((pos j : ℕ) : ℤ) + i + (k : ℤ)
    have hlo_u : 0 ≤ u := by
      dsimp only [u, pos]
      omega
    have hhi_u : u < (N n : ℤ) := by
      have hjlt : j.1 + 1 ≤ n + 1 := j.2
      have hmul : (j.1 + 1) * L ≤ (n + 1) * L := Nat.mul_le_mul_right L hjlt
      have hmul_z : ((j.1 : ℤ) * (L : ℤ) + (L : ℤ)) ≤ (N n : ℤ) := by
        have h1 : (j.1 : ℤ) * (L : ℤ) + (L : ℤ) = (((j.1 + 1) * L : ℕ) : ℤ) := by
          push_cast; ring
        rw [h1]
        exact_mod_cast hmul
      dsimp only [u, pos]
      have hcast : ((j.1 * L : ℕ) : ℤ) = (j.1 : ℤ) * (L : ℤ) := Nat.cast_mul j.1 L
      rw [hcast]
      have hik : i + (k : ℤ) < (L : ℤ) := by dsimp only [L]; omega
      linarith
    have hu_eq : u.toNat = j.1 * L + (i + (k : ℤ)).toNat := by
      dsimp only [u, pos]
      omega
    have hrem_lt : (i + (k : ℤ)).toNat < L := by
      dsimp only [L]
      omega
    have hdiv : u.toNat / L = j.1 := by
      rw [hu_eq, mul_comm j.1 L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod : u.toNat % L = (i + (k : ℤ)).toNat := by
      rw [hu_eq, mul_comm j.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hidx : ((u.toNat % L : ℕ) : ℤ) - (k : ℤ) = i := by
      rw [hmod]
      omega
    dsimp only [cfg]
    rw [dite_eq_left ⟨hlo_u, hhi_u⟩]
    have hfin : (⟨u.toNat / L, by
        rw [Nat.div_lt_iff_lt_mul hLpos]
        have hu_lt : u.toNat < N n := by omega
        exact hu_lt⟩ : Fin (d n)) = j := Fin.ext hdiv
    rw [hfin, hidx]
  refine ⟨fun hgf ↦ mem_symmCylinder_iff.mpr fun i hlo hhi ↦ ?_,
    fun hgt ↦ mem_symmCylinder_iff.mpr fun i hlo hhi ↦ ?_⟩
  · rw [coe_restrictShift_one_iterate]
    dsimp only
    rw [hval i hlo hhi, ite_eq_left hgf]
  · rw [coe_restrictShift_one_iterate]
    dsimp only
    rw [hval i hlo hhi, ite_eq_right (by simp [hgt])]

/-- In the two-sided full shift over any discrete alphabet $A$, the entropy-pair relation is the
full square $A^{\mathbb{Z}} \times A^{\mathbb{Z}}$. -/
theorem entropyPairsRel_top_subshift_eq_univ [DiscreteTopology A] :
    entropyPairsRel ((⊤ : SymbolicDynamics.FullShift.Subshift A ℤ).restrictShift 1) =
      Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_entropyPairsRel_iff, mem_univ, iff_true]
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr (isEntropyPair_top_subshift_of_ne hxy)

end SubshiftEntropyPairs

section Witnesses

/-- Positive witness over any nontrivial discrete alphabet $A$: the two-sided full shift admits an
entropy pair. -/
theorem exists_isEntropyPair_top_subshift {A : Type*} [Nontrivial A] [TopologicalSpace A]
    [DiscreteTopology A] :
    ∃ x y : (⊤ : SymbolicDynamics.FullShift.Subshift A ℤ),
      IsEntropyPair ((⊤ : SymbolicDynamics.FullShift.Subshift A ℤ).restrictShift 1) x y := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  refine ⟨⟨fun _ ↦ a, trivial⟩, ⟨fun _ ↦ b, trivial⟩, isEntropyPair_top_subshift_of_ne ?_⟩
  intro heq
  exact hab (congrFun (congrArg Subtype.val heq) 0)

/-- Concrete positive witness on `Bool`: the constant configurations `false` and `true` form an
entropy pair for the two-sided full shift on `Bool`. -/
theorem isEntropyPair_top_subshift_bool_const :
    IsEntropyPair ((⊤ : SymbolicDynamics.FullShift.Subshift Bool ℤ).restrictShift 1)
      ⟨fun _ ↦ false, trivial⟩ ⟨fun _ ↦ true, trivial⟩ := by
  refine isEntropyPair_top_subshift_of_ne ?_
  intro heq
  exact Bool.false_ne_true (congrFun (congrArg Subtype.val heq) 0)

/-- On any $T_{2.5}$ (Urysohn) space $X$, the identity map has no entropy pairs, so
`entropyPairsRel id` equals the diagonal. -/
theorem entropyPairsRel_id_eq_diag {X : Type*} [TopologicalSpace X] [T25Space X] :
    entropyPairsRel (id : X → X) = {p : X × X | p.1 = p.2} := by
  ext ⟨x, y⟩
  simp only [mem_entropyPairsRel_iff, mem_ofPred_eq, or_iff_left_iff_imp]
  intro hent
  obtain ⟨s, hs, t, ht, hdisj⟩ := exists_nhds_disjoint_closure hent.1
  have hle : akmCoverEntropy (id : X → X) Set.univ {(closure s)ᶜ, (closure t)ᶜ} ≤ 0 := by
    refine akmCoverEntropy_pair_eq_zero_of_disjoint_orbits fun z ↦ ?_
    by_cases hzs : z ∈ closure s
    · exact Or.inr fun k ↦ by simpa using Set.disjoint_left.mp hdisj hzs
    · exact Or.inl fun k ↦ by simpa using hzs
  have hpos := hent.2 (closure s) (closure t) isClosed_closure isClosed_closure
    (mem_of_superset hs subset_closure) (mem_of_superset ht subset_closure) hdisj
  exact (not_lt_of_ge hle hpos).elim

/-- Concrete negative witness on `Bool`: the entropy-pair relation of `id : Bool → Bool` is the
diagonal. -/
theorem entropyPairsRel_id_bool :
    entropyPairsRel (id : Bool → Bool) = {p : Bool × Bool | p.1 = p.2} :=
  entropyPairsRel_id_eq_diag

/-- Concrete negative witness on `Bool`: `(false, true)` is not an entropy pair for
`id : Bool → Bool`. -/
theorem not_isEntropyPair_id_bool : ¬ IsEntropyPair (id : Bool → Bool) false true := by
  intro h
  have hmem : (false, true) ∈ entropyPairsRel (id : Bool → Bool) := Or.inr h
  rw [entropyPairsRel_id_bool] at hmem
  exact Bool.false_ne_true hmem

end Witnesses

end Dynamics
