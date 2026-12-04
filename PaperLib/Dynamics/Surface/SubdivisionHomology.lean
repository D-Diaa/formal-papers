module

public import PaperLib.Dynamics.Surface.CoveringHomology
public import PaperLib.Dynamics.Surface.Subdivision

/-!
# Subdivision Chain Maps and Symplectic Homology Isomorphism of Origamis

Building on `PaperLib.Dynamics.Surface.Subdivision` and
`PaperLib.Dynamics.Surface.CoveringHomology`, this module develops the cellular chain collapse
map $\kappa_m : C_1(O^{(m)}; R) \to_R C_1(O; R)$ and cellular chain embedding
$\iota_m : C_1(O; R) \to_R C_1(O^{(m)}; R)$ on the $m \times m$ square subdivision $O^{(m)}$ of a
combinatorial origami $O$, descends them to first-homology maps
$(\kappa_m)_* : H_1(O^{(m)}; R) \to_R H_1(O; R)$ and
$(\iota_m)_* : H_1(O; R) \to_R H_1(O^{(m)}; R)$, proves the left-inverse identity
$(\kappa_m)_* \circ (\iota_m)_* = \mathrm{id}_{H_1(O; R)}$, holonomy scaling by $m$, and exact
symplecticity $\omega_{O^{(m)}}((\iota_m)_*(\alpha), (\iota_m)_*(\beta)) = \omega_O(\alpha, \beta)$
over arbitrary commutative rings, and establishes the symplectic $K$-linear isomorphism
$H_1(O; K) \simeq_K H_1(O^{(m)}; K)$ (and its zero-holonomy restriction
$H_1^{(0)}(O; K) \simeq_K H_1^{(0)}(O^{(m)}; K)$ in characteristic zero) for connected finite
origamis.

## Main declarations

- `Dynamics.Origami.subdivideChainCollapse`, `Dynamics.Origami.subdivideHomologyCollapse`:
  cellular chain collapse $\kappa_m$ and induced first-homology map $(\kappa_m)_*$ for every
  $m \in \mathbb{N}$.
- `Dynamics.Origami.subdivideChainEmbed`, `Dynamics.Origami.subdivideHomologyEmbed`: cellular
  chain embedding $\iota_m$ and induced first-homology map $(\iota_m)_*$ for positive $m$
  (`[NeZero m]`).
- `Dynamics.Origami.subdivideHomologyCollapse_comp_subdivideHomologyEmbed`,
  `Dynamics.Origami.injective_subdivideHomologyEmbed`,
  `Dynamics.Origami.holonomyMap_subdivideHomologyEmbed`,
  `Dynamics.Origami.holonomyMap_subdivideProj_subdivideHomologyEmbed`,
  `Dynamics.Origami.intersectionForm_subdivideHomologyEmbed`: left-inverse property, injectivity,
  holonomy scaling, `subdivideProj` holonomy compatibility, and preservation of the algebraic
  intersection form over arbitrary commutative rings.
- `Dynamics.Origami.subdivideHomologyEquiv`,
  `Dynamics.Origami.intersectionForm_subdivideHomologyEquiv`,
  `Dynamics.Origami.subdivideZeroHolonomyEquiv`,
  `Dynamics.Origami.intersectionForm_restrict_subdivideZeroHolonomyEquiv`: symplectic linear
  isomorphism $H_1(O; K) \simeq_K H_1(O^{(m)}; K)$ over arbitrary fields and zero-holonomy
  symplectic isomorphism $H_1^{(0)}(O; K) \simeq_K H_1^{(0)}(O^{(m)}; K)$ in characteristic zero.
- `Dynamics.Origami.IsCovering.subdivide`,
  `Dynamics.Origami.IsCovering.subdivideHomologyEmbed_comp_homologyPushforward`,
  `Dynamics.Origami.IsCovering.subdivideHomologyCollapse_comp_homologyPushforward`: functoriality
  of square subdivision and naturality of $(\iota_m)_*$ and $(\kappa_m)_*$ along origami coverings.
-/

@[expose] public section

namespace Dynamics

namespace Origami

section SubdivisionChainMaps

variable {Sq : Type*}

/-- Cellular $1$-chain collapse map $\kappa_m : C_1(O^{(m)}; R) \to_R C_1(O; R)$ sending horizontal
right-exit sub-edges `((a, i, -1), 0)` to `(a, 0)`, vertical top-exit sub-edges `((a, -1, j), 1)`
to `(a, 1)`, and all interior sub-edges to $0$. -/
noncomputable def subdivideChainCollapse (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R] :
    (O.subdivide m).Chain1 R →ₗ[R] O.Chain1 R :=
  Finsupp.linearCombination R fun e ↦
    if e.2 = 0 then
      if e.1.2.2 = -1 then Finsupp.single (e.1.1, 0) 1 else 0
    else
      if e.1.2.1 = -1 then Finsupp.single (e.1.1, 1) 1 else 0

/-- Definitional unfolding of `Origami.subdivideChainCollapse`. -/
lemma subdivideChainCollapse_def (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R] :
    O.subdivideChainCollapse m R =
      Finsupp.linearCombination R fun e ↦
        if e.2 = 0 then
          if e.1.2.2 = -1 then Finsupp.single (e.1.1, 0) 1 else 0
        else
          if e.1.2.1 = -1 then Finsupp.single (e.1.1, 1) 1 else 0 := rfl

/-- Evaluation of `O.subdivideChainCollapse m R` on a horizontal sub-edge generator. -/
@[simp, grind =]
lemma subdivideChainCollapse_single_zero (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R]
    (a : Sq) (i j : ZMod m) (r : R) :
    O.subdivideChainCollapse m R (Finsupp.single ((a, i, j), 0) r) =
      if j = -1 then Finsupp.single (a, 0) r else 0 := by
  rw [subdivideChainCollapse_def, Finsupp.linearCombination_single]
  by_cases hj : j = -1 <;> simp [hj]

/-- Evaluation of `O.subdivideChainCollapse m R` on a vertical sub-edge generator. -/
@[simp, grind =]
lemma subdivideChainCollapse_single_one (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R]
    (a : Sq) (i j : ZMod m) (r : R) :
    O.subdivideChainCollapse m R (Finsupp.single ((a, i, j), 1) r) =
      if i = -1 then Finsupp.single (a, 1) r else 0 := by
  rw [subdivideChainCollapse_def, Finsupp.linearCombination_single]
  by_cases hi : i = -1 <;> simp [hi]

/-- Cellular $1$-chain subdivision embedding $\iota_m : C_1(O; R) \to_R C_1(O^{(m)}; R)$ sending
`e_{a, 0}` to $\sum_{j \in \mathbb{Z}/m\mathbb{Z}} e_{(a, 0, j), 0}$ and `e_{a, 1}` to
$\sum_{i \in \mathbb{Z}/m\mathbb{Z}} e_{(a, i, 0), 1}$. -/
noncomputable def subdivideChainEmbed (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] : O.Chain1 R →ₗ[R] (O.subdivide m).Chain1 R :=
  Finsupp.linearCombination R fun e ↦
    if e.2 = 0 then ∑ j : ZMod m, Finsupp.single ((e.1, 0, j), 0) 1
    else ∑ i : ZMod m, Finsupp.single ((e.1, i, 0), 1) 1

/-- Definitional unfolding of `Origami.subdivideChainEmbed`. -/
lemma subdivideChainEmbed_def (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R] :
    O.subdivideChainEmbed m R =
      Finsupp.linearCombination R fun e ↦
        if e.2 = 0 then ∑ j : ZMod m, Finsupp.single ((e.1, 0, j), 0) 1
        else ∑ i : ZMod m, Finsupp.single ((e.1, i, 0), 1) 1 := rfl

/-- Evaluation of `O.subdivideChainEmbed m R` on a horizontal edge generator. -/
@[simp, grind =]
lemma subdivideChainEmbed_single_zero (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] (a : Sq) (r : R) :
    O.subdivideChainEmbed m R (Finsupp.single (a, 0) r) =
      ∑ j : ZMod m, Finsupp.single ((a, 0, j), 0) r := by
  simp [subdivideChainEmbed_def, Finset.smul_sum]

/-- Evaluation of `O.subdivideChainEmbed m R` on a vertical edge generator. -/
@[simp, grind =]
lemma subdivideChainEmbed_single_one (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] (a : Sq) (r : R) :
    O.subdivideChainEmbed m R (Finsupp.single (a, 1) r) =
      ∑ i : ZMod m, Finsupp.single ((a, i, 0), 1) r := by
  simp [subdivideChainEmbed_def, Finset.smul_sum]

/-- Horizontal coordinate formula for `O.subdivideChainEmbed m R x` on `((a, i, j), 0)`. -/
lemma subdivideChainEmbed_apply_zero (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R]
    (x : O.Chain1 R) (a : Sq) (i j : ZMod m) :
    O.subdivideChainEmbed m R x ((a, i, j), 0) = if i = 0 then x (a, 0) else 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂, ite_add_zero]
  | single e r =>
    rcases e with ⟨b, d⟩
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [subdivideChainEmbed_single_zero, Finsupp.finsetSum_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hb : b = a
        · subst hb; simp [Finsupp.single_apply]
        · simp [Ne.symm hb]
      · simp [hi]
    · rw [subdivideChainEmbed_single_one, Finsupp.finsetSum_apply]
      by_cases hi : i = 0 <;> simp [hi]

/-- Vertical coordinate formula for `O.subdivideChainEmbed m R x` on `((a, i, j), 1)`. -/
lemma subdivideChainEmbed_apply_one (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R]
    (x : O.Chain1 R) (a : Sq) (i j : ZMod m) :
    O.subdivideChainEmbed m R x ((a, i, j), 1) = if j = 0 then x (a, 1) else 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂, ite_add_zero]
  | single e r =>
    rcases e with ⟨b, d⟩
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · rw [subdivideChainEmbed_single_zero, Finsupp.finsetSum_apply]
      by_cases hj : j = 0 <;> simp [hj]
    · rw [subdivideChainEmbed_single_one, Finsupp.finsetSum_apply]
      by_cases hj : j = 0
      · subst hj
        by_cases hb : b = a
        · subst hb; simp [Finsupp.single_apply]
        · simp [Ne.symm hb]
      · simp [hj]

/-- Chain-level left-inverse identity $\kappa_m \circ \iota_m = \mathrm{id}_{C_1(O; R)}$. -/
@[simp, grind =]
theorem subdivideChainCollapse_comp_subdivideChainEmbed (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] :
    (O.subdivideChainCollapse m R).comp (O.subdivideChainEmbed m R) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun ⟨a, d⟩ ↦ LinearMap.ext fun r ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;> simp

end SubdivisionChainMaps

section SubdivisionHomologyCollapse

variable {Sq : Type*}

/-- Chain-complex commutation of `subdivideChainCollapse` with `boundary1` along `Prod.fst`. -/
theorem boundary1_comp_subdivideChainCollapse (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R] :
    (O.boundary1 R).comp (O.subdivideChainCollapse m R) =
      (Finsupp.lmapDomain R R Prod.fst).comp ((O.subdivide m).boundary1 R) := by
  refine Finsupp.lhom_ext' fun ⟨⟨a, i, j⟩, d⟩ ↦ LinearMap.ext fun r ↦ ?_
  have hi : i + 1 = 0 ↔ i = -1 := add_eq_zero_iff_eq_neg
  have hj : j + 1 = 0 ↔ j = -1 := add_eq_zero_iff_eq_neg
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainCollapse_single_zero,
      boundary1_single, Matrix.cons_val_zero, subdivide_σa_apply, map_sub,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    by_cases hj0 : j = -1 <;> simp [hj, hj0]
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainCollapse_single_one,
      boundary1_single, Matrix.cons_val_one, Matrix.cons_val_fin_one, subdivide_σb_apply,
      map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    by_cases hi0 : i = -1 <;> simp [hi, hi0]

/-- `O.subdivideChainCollapse m R` maps $1$-cycles of `O.subdivide m` into $1$-cycles of `O`. -/
lemma subdivideChainCollapse_mem_cycle1 (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R]
    {x : (O.subdivide m).Chain1 R} (hx : x ∈ (O.subdivide m).Cycle1 R) :
    O.subdivideChainCollapse m R x ∈ O.Cycle1 R := by
  rw [O.mem_cycle1_iff]
  have hc := LinearMap.congr_fun (O.boundary1_comp_subdivideChainCollapse m R) x
  simpa [((O.subdivide m).mem_cycle1_iff R x).mp hx] using hc

/-- Evaluation of `O.subdivideChainCollapse m R` on the corner-word chain of `(a, i, j)`. -/
lemma subdivideChainCollapse_schreierChain_cornerWord (O : Origami Sq) (m : ℕ) (R : Type*)
    [CommRing R] (a : Sq) (i j : ZMod m) :
    O.subdivideChainCollapse m R ((O.subdivide m).schreierChain R cornerWord (a, i, j)) =
      if i = -1 ∧ j = -1 then O.schreierChain R cornerWord a else 0 := by
  rw [(O.subdivide m).schreierChain_cornerWord R (a, i, j)]
  simp only [map_sub, map_add, subdivideChainCollapse_single_one,
    subdivideChainCollapse_single_zero, subdivide_σb_apply, subdivide_σa_apply,
    cornerPerm_subdivide_apply]
  by_cases hi0 : i = -1 <;> by_cases hj0 : j = -1
  · simp only [hi0, hj0, and_self, ↓reduceIte, neg_add_cancel]
    rw [O.schreierChain_cornerWord R a]
  · simp [add_eq_zero_iff_eq_neg, hi0, hj0]
  · simp [add_eq_zero_iff_eq_neg, hi0, hj0]
  · simp [hi0, hj0]

/-- `subdivideChainCollapse` sends the $2$-boundary of any corner vertex `[(a, -1, -1)]` to
`O.vertexBoundaryChain R (O.vertexMk a)`. -/
@[grind =]
theorem subdivideChainCollapse_vertexBoundaryChain_corner (O : Origami Sq) (m : ℕ) (R : Type*)
    [CommRing R] (a : Sq) :
    O.subdivideChainCollapse m R
        ((O.subdivide m).vertexBoundaryChain R ((O.subdivide m).vertexMk (a, -1, -1))) =
      O.vertexBoundaryChain R (O.vertexMk a) := by
  have hram : (O.subdivide m).vertexRamification ((O.subdivide m).vertexMk (a, -1, -1)) =
      O.vertexRamification (O.vertexMk a) := by
    rw [← O.subdivideVertexEmbed_vertexMk m a, O.vertexRamification_subdivideVertexEmbed m]
  rw [vertexBoundaryChain_vertexMk, vertexBoundaryChain_vertexMk, hram,
    (O.subdivide m).schreierChain_pow, O.schreierChain_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [freeMonodromyHom_cornerWord, freeMonodromyHom_cornerWord, ← zpow_natCast,
    cornerPerm_subdivide_zpow_apply, zpow_natCast]
  simp [O.subdivideChainCollapse_schreierChain_cornerWord]

/-- `subdivideChainCollapse` commutes with `vertexBoundaryChain` along `O.subdivideVertexEmbed m`.
-/
@[simp, grind =]
theorem subdivideChainCollapse_vertexBoundaryChain_subdivideVertexEmbed (O : Origami Sq) (m : ℕ)
    (R : Type*) [CommRing R] (v : O.Vertices) :
    O.subdivideChainCollapse m R
        ((O.subdivide m).vertexBoundaryChain R (O.subdivideVertexEmbed m v)) =
      O.vertexBoundaryChain R v := by
  obtain ⟨a, rfl⟩ := O.vertexMk_surjective v
  exact O.subdivideChainCollapse_vertexBoundaryChain_corner m R a

/-- `subdivideChainCollapse` sends the $2$-boundary of every interior subsquare vertex
`[(a, i, j)]` with `(i, j) ≠ (-1, -1)` to $0$. -/
@[grind =]
theorem subdivideChainCollapse_vertexBoundaryChain_of_ne (O : Origami Sq) (m : ℕ) (R : Type*)
    [CommRing R] (a : Sq) {i j : ZMod m} (h : (i, j) ≠ (-1, -1)) :
    O.subdivideChainCollapse m R
        ((O.subdivide m).vertexBoundaryChain R ((O.subdivide m).vertexMk (a, i, j))) = 0 := by
  have hne : ¬ (i = -1 ∧ j = -1) := fun hc ↦ h (Prod.ext hc.1 hc.2)
  rw [vertexBoundaryChain_vertexMk, O.vertexRamification_subdivide_of_ne m a h, pow_one,
    O.subdivideChainCollapse_schreierChain_cornerWord]
  simp [hne]

/-- `O.subdivideChainCollapse m R` maps $2$-boundaries of `O.subdivide m` into $B_1(O; R)$. -/
lemma subdivideChainCollapse_boundary2_mem (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R]
    (w : (O.subdivide m).Chain2 R) :
    O.subdivideChainCollapse m R ((O.subdivide m).boundary2 R w) ∈ O.Boundary1 R := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact (O.Boundary1 R).add_mem ih₁ ih₂
  | single v r =>
    obtain ⟨⟨a, i, j⟩, rfl⟩ := (O.subdivide m).vertexMk_surjective v
    rw [boundary2_single, map_smul]
    refine (O.Boundary1 R).smul_mem r ?_
    by_cases h : (i, j) = (-1, -1)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [O.subdivideChainCollapse_vertexBoundaryChain_corner m R a]
      exact ⟨Finsupp.single (O.vertexMk a) 1, by simp⟩
    · rw [O.subdivideChainCollapse_vertexBoundaryChain_of_ne m R a h]
      exact (O.Boundary1 R).zero_mem

/-- Cellular first-homology collapse map $(\kappa_m)_* : H_1(O^{(m)}; R) \to_R H_1(O; R)$ induced
by `O.subdivideChainCollapse m R`. -/
noncomputable def subdivideHomologyCollapse (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R] :
    (O.subdivide m).Homology1 R →ₗ[R] O.Homology1 R :=
  (O.subdivide m).homologyLift R
    ((O.homologyMk R).comp
      (LinearMap.codRestrict (O.Cycle1 R)
        ((O.subdivideChainCollapse m R).comp ((O.subdivide m).Cycle1 R).subtype)
        fun z ↦ O.subdivideChainCollapse_mem_cycle1 m R z.2))
    fun w ↦ (O.homologyMk_eq_zero_iff R _).mpr (O.subdivideChainCollapse_boundary2_mem m R w)

/-- Definitional unfolding of `Origami.subdivideHomologyCollapse`. -/
lemma subdivideHomologyCollapse_def (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R] :
    O.subdivideHomologyCollapse m R =
      (O.subdivide m).homologyLift R
        ((O.homologyMk R).comp
          (LinearMap.codRestrict (O.Cycle1 R)
            ((O.subdivideChainCollapse m R).comp ((O.subdivide m).Cycle1 R).subtype)
            fun z ↦ O.subdivideChainCollapse_mem_cycle1 m R z.2))
        (fun w ↦ (O.homologyMk_eq_zero_iff R _).mpr
          (O.subdivideChainCollapse_boundary2_mem m R w)) := rfl

/-- Evaluation of `O.subdivideHomologyCollapse m R` on a homology class `[z]`. -/
@[simp, grind =]
lemma subdivideHomologyCollapse_homologyMk (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R]
    (z : (O.subdivide m).Cycle1 R) :
    O.subdivideHomologyCollapse m R ((O.subdivide m).homologyMk R z) =
      O.homologyMk R ⟨O.subdivideChainCollapse m R z.1,
        O.subdivideChainCollapse_mem_cycle1 m R z.2⟩ := rfl

end SubdivisionHomologyCollapse

section SubdivisionHomologyEmbed

variable {Sq : Type*}

private lemma sum_zmod_ite_shift_sub {M : Type*} [AddCommGroup M] (m : ℕ) [NeZero m]
    (g : Sq → ZMod m → M) (a b : Sq) :
    (∑ x : ZMod m, g (if x + 1 = 0 then b else a) (x + 1)) - ∑ x : ZMod m, g a x =
      g b 0 - g a 0 := by
  have hshift : ∑ x : ZMod m, g (if x + 1 = 0 then b else a) (x + 1) =
      ∑ u : ZMod m, g (if u = 0 then b else a) u :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun u ↦ g (if u = 0 then b else a) u
  rw [hshift, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
    ← Finset.add_sum_erase Finset.univ (g a) (Finset.mem_univ 0)]
  have herase : ∑ u ∈ Finset.univ.erase (0 : ZMod m), g (if u = 0 then b else a) u =
      ∑ u ∈ Finset.univ.erase (0 : ZMod m), g a u :=
    Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
  rw [herase]; simp only [↓reduceIte]; abel

/-- Chain-complex commutation of `subdivideChainEmbed` with `boundary1` along `a ↦ (a, 0, 0)`. -/
theorem boundary1_comp_subdivideChainEmbed (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] :
    ((O.subdivide m).boundary1 R).comp (O.subdivideChainEmbed m R) =
      (Finsupp.lmapDomain R R (fun a : Sq ↦ (a, (0 : ZMod m), (0 : ZMod m)))).comp
        (O.boundary1 R) := by
  refine Finsupp.lhom_ext' fun ⟨a, d⟩ ↦ LinearMap.ext fun r ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainEmbed_single_zero,
      map_sum, boundary1_single, Matrix.cons_val_zero, subdivide_σa_apply,
      Finset.sum_sub_distrib, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact sum_zmod_ite_shift_sub m (fun s u ↦ Finsupp.single (s, (0 : ZMod m), u) r) a (O.σa a)
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subdivideChainEmbed_single_one,
      map_sum, boundary1_single, Matrix.cons_val_one, Matrix.cons_val_fin_one, subdivide_σb_apply,
      Finset.sum_sub_distrib, map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact sum_zmod_ite_shift_sub m (fun s u ↦ Finsupp.single (s, u, (0 : ZMod m)) r) a (O.σb a)

/-- `O.subdivideChainEmbed m R` maps $1$-cycles of `O` into $1$-cycles of `O.subdivide m`. -/
lemma subdivideChainEmbed_mem_cycle1 (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R]
    {x : O.Chain1 R} (hx : x ∈ O.Cycle1 R) :
    O.subdivideChainEmbed m R x ∈ (O.subdivide m).Cycle1 R := by
  rw [(O.subdivide m).mem_cycle1_iff]
  have hc := LinearMap.congr_fun (O.boundary1_comp_subdivideChainEmbed m R) x
  simpa [(O.mem_cycle1_iff R x).mp hx] using hc

private lemma sum_subdivide_cornerWord_apply_zero [DecidableEq Sq] (O : Origami Sq) (m : ℕ)
    [NeZero m] (R : Type*) [CommRing R] (t a : Sq) (i j : ZMod m) :
    (∑ p : ZMod m × ZMod m,
        (O.subdivide m).schreierChain R cornerWord (t, p.1, p.2)) ((a, i, j), 0) =
      (if (if i = 0 then O.σb t else t) = a then (1 : R) else 0) -
        (if (if i = -1 ∧ j = -1 then O.cornerPerm t else t) = a then (1 : R) else 0) := by
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ p : ZMod m × ZMod m,
      (O.subdivide m).schreierChain R cornerWord (t, p.1, p.2) ((a, i, j), 0) =
        (if p.2 = j ∧ p.1 = i - 1 ∧ (if p.1 = -1 then O.σb t else t) = a then (1 : R) else 0) -
          (if p.2 = j ∧ p.1 = i ∧ (if p.1 = -1 ∧ p.2 = -1 then O.cornerPerm t else t) = a
            then (1 : R) else 0) := fun ⟨p₁, p₂⟩ ↦ by
    rw [(O.subdivide m).schreierChain_cornerWord R (t, p₁, p₂)]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, one_ne_zero, and_false, and_true, ↓reduceIte, zero_add, sub_zero,
      subdivide_σb_apply, add_eq_zero_iff_eq_neg, cornerPerm_subdivide_apply]
    have h1 : (p₁ + 1 = i) ↔ (p₁ = i - 1) :=
      ⟨eq_sub_of_add_eq, fun h ↦ h ▸ sub_add_cancel i 1⟩
    simp only [h1]
    congr 1 <;> exact if_congr (by tauto) rfl rfl
  simp_rw [hterm, Finset.sum_sub_distrib, Fintype.sum_prod_type, ite_and]
  simp

private lemma sum_subdivide_cornerWord_apply_one [DecidableEq Sq] (O : Origami Sq) (m : ℕ)
    [NeZero m] (R : Type*) [CommRing R] (t a : Sq) (i j : ZMod m) :
    (∑ p : ZMod m × ZMod m,
        (O.subdivide m).schreierChain R cornerWord (t, p.1, p.2)) ((a, i, j), 1) =
      (if t = a then (1 : R) else 0) -
        (if (if j = 0 then (if i = -1 then O.σa (O.cornerPerm t) else O.σa t) else t) = a
          then (1 : R) else 0) := by
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ p : ZMod m × ZMod m,
      (O.subdivide m).schreierChain R cornerWord (t, p.1, p.2) ((a, i, j), 1) =
        (if p.1 = i ∧ p.2 = j ∧ t = a then (1 : R) else 0) -
          (if p.1 = i ∧ p.2 = j - 1 ∧
              (if p.2 = -1 then (if p.1 = -1 then O.σa (O.cornerPerm t) else O.σa t) else t) = a
            then (1 : R) else 0) := fun ⟨p₁, p₂⟩ ↦ by
    rw [(O.subdivide m).schreierChain_cornerWord R (t, p₁, p₂)]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, Finsupp.single_apply,
      Prod.mk.injEq, zero_ne_one, and_false, and_true, ↓reduceIte, add_zero, sub_zero,
      subdivide_σa_apply, add_eq_zero_iff_eq_neg, cornerPerm_subdivide_apply]
    have h1 : (p₂ + 1 = j) ↔ (p₂ = j - 1) :=
      ⟨eq_sub_of_add_eq, fun h ↦ h ▸ sub_add_cancel j 1⟩
    simp only [h1]
    congr 1
    · exact if_congr (by tauto) rfl rfl
    · refine if_congr ?_ rfl rfl
      by_cases hp₂ : p₂ = -1 <;> by_cases hp₁ : p₁ = -1 <;> simp [hp₁, hp₂] <;> tauto
  simp_rw [hterm, Finset.sum_sub_distrib, Fintype.sum_prod_type, ite_and]
  simp

private lemma sum_subdivide_schreierChain_cornerWord_orbit (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] (s : Sq) (hp : 0 < Function.minimalPeriod O.cornerPerm s) :
    (∑ k ∈ Finset.range (Function.minimalPeriod O.cornerPerm s),
        ∑ p : ZMod m × ZMod m,
          (O.subdivide m).schreierChain R cornerWord ((O.cornerPerm ^ k) s, p.1, p.2)) =
      O.subdivideChainEmbed m R
        (O.schreierChain R (cornerWord ^ Function.minimalPeriod O.cornerPerm s) s) := by
  classical
  set n := Function.minimalPeriod O.cornerPerm s
  obtain ⟨n₀, hn₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hfix : (O.cornerPerm ^ (n₀ + 1)) s = s := by
    rw [← Nat.succ_eq_add_one, ← hn₀]
    exact O.cornerPerm.pow_minimalPeriod s
  have hperm_sum : ∀ f : Sq → R,
      ∑ k ∈ Finset.range n, f (O.cornerPerm ((O.cornerPerm ^ k) s)) =
        ∑ k ∈ Finset.range n, f ((O.cornerPerm ^ k) s) := fun f ↦ by
    have hstep : ∀ k : ℕ, O.cornerPerm ((O.cornerPerm ^ k) s) = (O.cornerPerm ^ (k + 1)) s :=
      fun k ↦ by rw [pow_succ']; rfl
    rw [hn₀, Nat.succ_eq_add_one]; simp_rw [hstep]
    have h1 := Finset.sum_range_succ' (fun k ↦ f ((O.cornerPerm ^ k) s)) n₀
    have h2 := Finset.sum_range_succ (fun k ↦ f ((O.cornerPerm ^ (k + 1)) s)) n₀
    rw [pow_zero, Equiv.Perm.one_apply] at h1; rw [h2, hfix, h1]
  have h0_eq : ∀ u : ZMod m, (0 : ZMod m) = -1 → u = -1 := fun u h01 ↦ by
    have h10 : (1 : ZMod m) = 0 := by
      have h := congr_arg (· + 1) h01; rwa [zero_add, neg_add_cancel] at h
    have : Subsingleton (ZMod m) := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim u (-1)
  ext ⟨⟨a, i, j⟩, d⟩
  rw [O.schreierChain_pow, freeMonodromyHom_cornerWord, map_sum,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
  · simp_rw [sum_subdivide_cornerWord_apply_zero O m R _ a i j,
      O.subdivideChainEmbed_apply_zero m R _ a i j, O.schreierChain_cornerWord R]
    rw [Finset.sum_sub_distrib]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply, Prod.mk.injEq, one_ne_zero, and_false, and_true, zero_add, sub_zero,
        Finset.sum_sub_distrib]
      congr 1
      by_cases h01 : (0 : ZMod m) = -1
      · simp [h01, h0_eq j h01]
      · simp only [h01, false_and, ↓reduceIte]
        exact (hperm_sum fun t ↦ if t = a then (1 : R) else 0).symm
    · simp only [hi0, ↓reduceIte, Finset.sum_const_zero]
      by_cases hij : i = -1 ∧ j = -1
      · simp only [hij, and_self, ↓reduceIte]
        exact sub_eq_zero.mpr (hperm_sum fun t ↦ if t = a then (1 : R) else 0).symm
      · simp [hij]
  · simp_rw [sum_subdivide_cornerWord_apply_one O m R _ a i j,
      O.subdivideChainEmbed_apply_one m R _ a i j, O.schreierChain_cornerWord R]
    rw [Finset.sum_sub_distrib]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply, Prod.mk.injEq, zero_ne_one, and_false, and_true, add_zero, sub_zero,
        Finset.sum_sub_distrib]
      congr 1
      by_cases hi_neg : i = -1
      · simp [hi_neg]
      · simp only [hi_neg, ↓reduceIte]
        exact (hperm_sum fun t ↦ if O.σa t = a then (1 : R) else 0).symm
    · simp [hj0]

/-- `O.subdivideChainEmbed m R` maps $2$-boundaries of `O` into $B_1(O^{(m)}; R)$. -/
lemma subdivideChainEmbed_boundary2_mem (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] (w : O.Chain2 R) :
    O.subdivideChainEmbed m R (O.boundary2 R w) ∈ (O.subdivide m).Boundary1 R := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, map_add]
    exact ((O.subdivide m).Boundary1 R).add_mem ih₁ ih₂
  | single v r =>
    obtain ⟨s, rfl⟩ := O.vertexMk_surjective v
    rw [boundary2_single, map_smul]
    refine ((O.subdivide m).Boundary1 R).smul_mem r ?_
    rw [vertexBoundaryChain_vertexMk, vertexRamification_vertexMk]
    rcases Nat.eq_zero_or_pos (Function.minimalPeriod O.cornerPerm s) with hp0 | hp_pos
    · rw [hp0, pow_zero, schreierChain_one, map_zero]
      exact ((O.subdivide m).Boundary1 R).zero_mem
    · rw [← sum_subdivide_schreierChain_cornerWord_orbit O m R s hp_pos]
      have hsplit : ∀ k : ℕ,
          ∑ p : ZMod m × ZMod m,
              (O.subdivide m).schreierChain R cornerWord ((O.cornerPerm ^ k) s, p.1, p.2) =
            (O.subdivide m).schreierChain R cornerWord ((O.cornerPerm ^ k) s, -1, -1) +
              ∑ p ∈ Finset.univ.filter (fun p : ZMod m × ZMod m ↦ p ≠ (-1, -1)),
                (O.subdivide m).schreierChain R cornerWord ((O.cornerPerm ^ k) s, p.1, p.2) :=
          fun k ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((-1 : ZMod m), (-1 : ZMod m)))]
        congr 2; ext p; simp [and_comm]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      refine ((O.subdivide m).Boundary1 R).add_mem ?_ ?_
      · have hram : (O.subdivide m).vertexRamification ((O.subdivide m).vertexMk (s, -1, -1)) =
            Function.minimalPeriod O.cornerPerm s := by
          rw [← O.subdivideVertexEmbed_vertexMk m s, O.vertexRamification_subdivideVertexEmbed m,
            vertexRamification_vertexMk]
        have hcorner : ∑ k ∈ Finset.range (Function.minimalPeriod O.cornerPerm s),
            (O.subdivide m).schreierChain R cornerWord ((O.cornerPerm ^ k) s, -1, -1) =
            (O.subdivide m).boundary2 R
              (Finsupp.single ((O.subdivide m).vertexMk (s, -1, -1)) 1) := by
          rw [boundary2_single, one_smul, vertexBoundaryChain_vertexMk, hram,
            (O.subdivide m).schreierChain_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [freeMonodromyHom_cornerWord, ← zpow_natCast ((O.subdivide m).cornerPerm) k,
            cornerPerm_subdivide_zpow_apply, zpow_natCast]
          simp
        rw [hcorner]
        exact ⟨Finsupp.single ((O.subdivide m).vertexMk (s, -1, -1)) 1, rfl⟩
      · refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun p hp_ne ↦ ?_
        have hne : (p.1, p.2) ≠ (-1, -1) := (Finset.mem_filter.mp hp_ne).2
        refine ⟨Finsupp.single ((O.subdivide m).vertexMk ((O.cornerPerm ^ k) s, p.1, p.2)) 1, ?_⟩
        rw [boundary2_single, one_smul, vertexBoundaryChain_vertexMk,
          O.vertexRamification_subdivide_of_ne m _ hne, pow_one]

/-- Cellular first-homology subdivision embedding
$(\iota_m)_* : H_1(O; R) \to_R H_1(O^{(m)}; R)$ induced by `O.subdivideChainEmbed m R`. -/
noncomputable def subdivideHomologyEmbed (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] : O.Homology1 R →ₗ[R] (O.subdivide m).Homology1 R :=
  O.homologyLift R
    (((O.subdivide m).homologyMk R).comp
      (LinearMap.codRestrict ((O.subdivide m).Cycle1 R)
        ((O.subdivideChainEmbed m R).comp (O.Cycle1 R).subtype)
        fun z ↦ O.subdivideChainEmbed_mem_cycle1 m R z.2))
    fun w ↦ ((O.subdivide m).homologyMk_eq_zero_iff R _).mpr
      (O.subdivideChainEmbed_boundary2_mem m R w)

/-- Definitional unfolding of `Origami.subdivideHomologyEmbed`. -/
lemma subdivideHomologyEmbed_def (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*) [CommRing R] :
    O.subdivideHomologyEmbed m R =
      O.homologyLift R
        (((O.subdivide m).homologyMk R).comp
          (LinearMap.codRestrict ((O.subdivide m).Cycle1 R)
            ((O.subdivideChainEmbed m R).comp (O.Cycle1 R).subtype)
            fun z ↦ O.subdivideChainEmbed_mem_cycle1 m R z.2))
        (fun w ↦ ((O.subdivide m).homologyMk_eq_zero_iff R _).mpr
          (O.subdivideChainEmbed_boundary2_mem m R w)) := rfl

/-- Evaluation of `O.subdivideHomologyEmbed m R` on a homology class `[z]`. -/
@[simp, grind =]
lemma subdivideHomologyEmbed_homologyMk (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] (z : O.Cycle1 R) :
    O.subdivideHomologyEmbed m R (O.homologyMk R z) =
      (O.subdivide m).homologyMk R ⟨O.subdivideChainEmbed m R z.1,
        O.subdivideChainEmbed_mem_cycle1 m R z.2⟩ := rfl

end SubdivisionHomologyEmbed

section SubdivisionHomologyProperties

variable {Sq : Type*}

/-- Left-inverse identity $(\kappa_m)_* \circ (\iota_m)_* = \mathrm{id}_{H_1(O; R)}$ over any
commutative ring $R$. -/
@[simp, grind =]
theorem subdivideHomologyCollapse_comp_subdivideHomologyEmbed (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] :
    (O.subdivideHomologyCollapse m R).comp (O.subdivideHomologyEmbed m R) = LinearMap.id := by
  refine O.homology_hom_ext R fun z ↦ ?_
  simp only [LinearMap.comp_apply, subdivideHomologyEmbed_homologyMk,
    subdivideHomologyCollapse_homologyMk, LinearMap.id_apply]
  congr 1; ext1
  exact LinearMap.congr_fun (O.subdivideChainCollapse_comp_subdivideChainEmbed m R) z.1

/-- Pointwise left-inverse identity $(\kappa_m)_*((\iota_m)_*(\alpha)) = \alpha$ over any
commutative ring $R$. -/
@[simp, grind =]
lemma subdivideHomologyCollapse_subdivideHomologyEmbed_apply (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] (α : O.Homology1 R) :
    O.subdivideHomologyCollapse m R (O.subdivideHomologyEmbed m R α) = α :=
  LinearMap.congr_fun (O.subdivideHomologyCollapse_comp_subdivideHomologyEmbed m R) α

/-- Over every commutative ring $R$, `O.subdivideHomologyEmbed m R` is injective (`[NeZero m]`). -/
theorem injective_subdivideHomologyEmbed (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] :
    Function.Injective (O.subdivideHomologyEmbed m R) :=
  Function.LeftInverse.injective (O.subdivideHomologyCollapse_subdivideHomologyEmbed_apply m R)

/-- Surjectivity of `O.subdivideHomologyCollapse m R` over every commutative ring $R$
(`[NeZero m]`). -/
theorem surjective_subdivideHomologyCollapse (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] :
    Function.Surjective (O.subdivideHomologyCollapse m R) :=
  Function.RightInverse.surjective (O.subdivideHomologyCollapse_subdivideHomologyEmbed_apply m R)

/-- `subdivideHomologyEmbed` scales torus holonomy by $m$:
$\mathrm{hol}_{O^{(m)}}((\iota_m)_*(\alpha)) = m \cdot \mathrm{hol}_O(\alpha)$. -/
theorem holonomyMap_subdivideHomologyEmbed (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] (α : O.Homology1 R) :
    (O.subdivide m).holonomyMap R (O.subdivideHomologyEmbed m R α) =
      m • O.holonomyMap R α := by
  have hchain : ((O.subdivide m).chain1Holonomy R).comp (O.subdivideChainEmbed m R) =
      m • O.chain1Holonomy R := by
    refine Finsupp.lhom_ext' fun ⟨a, d⟩ ↦ LinearMap.ext fun r ↦ ?_
    ext c
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;>
      simp [Finset.sum_apply, Finset.sum_const, ZMod.card]
  obtain ⟨z, rfl⟩ := O.surjective_homologyMk R α
  simp only [subdivideHomologyEmbed_homologyMk, holonomyMap_homologyMk]
  exact LinearMap.congr_fun hchain z.1

/-- Compatibility of `holonomyMap` with the grid-position covering `subdivideProj Sq m`: pushing
forward along `isCovering_subdivideProj` preserves torus holonomy. -/
theorem holonomyMap_subdivideProj_pushforward (O : Origami Sq) (m : ℕ) (R : Type*) [CommRing R]
    (β : (O.subdivide m).Homology1 R) :
    (torus m).holonomyMap R ((O.isCovering_subdivideProj m).homologyPushforward R β) =
      (O.subdivide m).holonomyMap R β := by
  rw [(torus m).holonomyMap_eq_trivialEquiv_comp_pushforward R,
    (O.subdivide m).holonomyMap_eq_trivialEquiv_comp_pushforward R, LinearMap.comp_apply,
    LinearMap.comp_apply, ← LinearMap.comp_apply
      ((isCovering_unitProjection (torus m)).homologyPushforward R),
    ← IsCovering.homologyPushforward_comp]

/-- Compatibility of `subdivideHomologyEmbed`, `subdivideProj`, and `holonomyMap`: pushing forward
`O.subdivideHomologyEmbed m R α` to `Origami.torus m` along `subdivideProj Sq m` has holonomy
`m • O.holonomyMap R α`. -/
theorem holonomyMap_subdivideProj_subdivideHomologyEmbed (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] (α : O.Homology1 R) :
    (torus m).holonomyMap R
        ((O.isCovering_subdivideProj m).homologyPushforward R
          (O.subdivideHomologyEmbed m R α)) =
      m • O.holonomyMap R α := by
  rw [O.holonomyMap_subdivideProj_pushforward m R, O.holonomyMap_subdivideHomologyEmbed m R α]

/-- `subdivideHomologyEmbed` maps `O.zeroHolonomySubmodule R` into
`(O.subdivide m).zeroHolonomySubmodule R`. -/
lemma subdivideHomologyEmbed_mem_zeroHolonomySubmodule (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] {α : O.Homology1 R} (hα : α ∈ O.zeroHolonomySubmodule R) :
    O.subdivideHomologyEmbed m R α ∈ (O.subdivide m).zeroHolonomySubmodule R := by
  rw [mem_zeroHolonomySubmodule_iff] at hα ⊢
  rw [O.holonomyMap_subdivideHomologyEmbed m R α, hα, smul_zero]

/-- Over a ring with no `ℕ`-torsion (`[NoZeroSMulDivisors ℕ R]`),
`O.subdivideHomologyEmbed m R α ∈ (O.subdivide m).zeroHolonomySubmodule R ↔
α ∈ O.zeroHolonomySubmodule R`. -/
@[grind =]
theorem mem_zeroHolonomySubmodule_subdivideHomologyEmbed_iff (O : Origami Sq) (m : ℕ) [NeZero m]
    (R : Type*) [CommRing R] [NoZeroSMulDivisors ℕ R] (α : O.Homology1 R) :
    O.subdivideHomologyEmbed m R α ∈ (O.subdivide m).zeroHolonomySubmodule R ↔
      α ∈ O.zeroHolonomySubmodule R := by
  refine ⟨fun h ↦ ?_, O.subdivideHomologyEmbed_mem_zeroHolonomySubmodule m R⟩
  rw [mem_zeroHolonomySubmodule_iff, O.holonomyMap_subdivideHomologyEmbed m R α,
    smul_eq_zero] at h
  exact h.resolve_left (NeZero.ne m)

/-- Symplecticity of `subdivideHomologyEmbed`: over every commutative ring $R$, the cellular
subdivision embedding preserves the algebraic intersection form on $H_1(O; R)$. -/
theorem intersectionForm_subdivideHomologyEmbed (O : Origami Sq) (m : ℕ) [NeZero m] (R : Type*)
    [CommRing R] (α β : O.Homology1 R) :
    (O.subdivide m).intersectionForm R (O.subdivideHomologyEmbed m R α)
        (O.subdivideHomologyEmbed m R β) =
      O.intersectionForm R α β := by
  obtain ⟨z₁, rfl⟩ := O.surjective_homologyMk R α
  obtain ⟨z₂, rfl⟩ := O.surjective_homologyMk R β
  simp only [subdivideHomologyEmbed_homologyMk, intersectionForm_homologyMk]
  have hlin : ∀ u : O.Chain1 R,
      (O.subdivide m).chainIntersectionPairing R (O.subdivideChainEmbed m R u)
        (O.subdivideChainEmbed m R z₂.1) =
      O.chainIntersectionPairing R u z₂.1 := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single e r =>
      rcases e with ⟨a, d⟩
      rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
      · rw [subdivideChainEmbed_single_zero, map_sum, LinearMap.sum_apply,
          O.chainIntersectionPairing_single_zero]
        have hterm : ∀ j : ZMod m,
            (O.subdivide m).chainIntersectionPairing R (Finsupp.single ((a, 0, j), 0) r)
              (O.subdivideChainEmbed m R z₂.1) =
            if j = 0 then r * z₂.1 (O.σb⁻¹ a, 1) else 0 := fun j ↦ by
          rw [(O.subdivide m).chainIntersectionPairing_single_zero, subdivide_σb_inv_apply]
          simp only [↓reduceIte, zero_sub]
          rw [O.subdivideChainEmbed_apply_one]
          by_cases hj : j = 0 <;> simp [hj]
        simp_rw [hterm]
        simp
      · rw [subdivideChainEmbed_single_one, map_sum, LinearMap.sum_apply,
          O.chainIntersectionPairing_single_one]
        have hterm : ∀ i : ZMod m,
            (O.subdivide m).chainIntersectionPairing R (Finsupp.single ((a, i, 0), 1) r)
              (O.subdivideChainEmbed m R z₂.1) =
            if i = 0 then -(r * z₂.1 (O.σa⁻¹ a, 0)) else 0 := fun i ↦ by
          rw [(O.subdivide m).chainIntersectionPairing_single_one, subdivide_σa_inv_apply]
          simp only [↓reduceIte, zero_sub]
          rw [O.subdivideChainEmbed_apply_zero]
          by_cases hi : i = 0 <;> simp [hi]
        simp_rw [hterm]
        simp
  exact hlin z₁.1

end SubdivisionHomologyProperties

section SubdivisionHomologyEquiv

variable {Sq : Type*}

/-- Over any field $K$ and finite connected origami $O$ with $m > 0$ (`[NeZero m]`),
`subdivideHomologyEmbed m K` and `subdivideHomologyCollapse m K` satisfy
$(\iota_m)_* \circ (\kappa_m)_* = \mathrm{id}_{H_1(O^{(m)}; K)}$. -/
@[grind =]
theorem subdivideHomologyEmbed_comp_subdivideHomologyCollapse [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K] :
    (O.subdivideHomologyEmbed m K).comp (O.subdivideHomologyCollapse m K) = LinearMap.id := by
  cases nonempty_fintype Sq
  have hconn_sub : (O.subdivide m).IsConnected := (O.isConnected_subdivide_iff m).mpr hconn
  have hrank : Module.finrank K (O.Homology1 K) =
      Module.finrank K ((O.subdivide m).Homology1 K) := by
    rw [O.finrank_homology1 K hconn, (O.subdivide m).finrank_homology1 K hconn_sub,
      O.genus_subdivide m]
  have hsurj : Function.Surjective (O.subdivideHomologyEmbed m K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp
      (O.injective_subdivideHomologyEmbed m K)
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  simp

/-- Pointwise right-inverse identity $(\iota_m)_*((\kappa_m)_*(\beta)) = \beta$ over any field $K$
for a finite connected origami $O$ with `[NeZero m]`. -/
@[grind =]
lemma subdivideHomologyEmbed_subdivideHomologyCollapse_apply [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K]
    (β : (O.subdivide m).Homology1 K) :
    O.subdivideHomologyEmbed m K (O.subdivideHomologyCollapse m K β) = β :=
  LinearMap.congr_fun (O.subdivideHomologyEmbed_comp_subdivideHomologyCollapse hconn m K) β

/-- Canonical symplectic $K$-linear isomorphism $H_1(O; K) \simeq_K H_1(O^{(m)}; K)$ for a finite
connected origami $O$ and $m > 0$ (`[NeZero m]`) over any field $K$, with forward map
`O.subdivideHomologyEmbed m K` and inverse `O.subdivideHomologyCollapse m K`. -/
noncomputable def subdivideHomologyEquiv [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    (m : ℕ) [NeZero m] (K : Type*) [Field K] :
    O.Homology1 K ≃ₗ[K] (O.subdivide m).Homology1 K :=
  LinearEquiv.ofLinearMap
    (O.subdivideHomologyEmbed m K)
    (O.subdivideHomologyCollapse m K)
    (O.subdivideHomologyEmbed_comp_subdivideHomologyCollapse hconn m K)
    (O.subdivideHomologyCollapse_comp_subdivideHomologyEmbed m K)

/-- Definitional unfolding of the underlying linear map of `Origami.subdivideHomologyEquiv`. -/
lemma subdivideHomologyEquiv_def [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected) (m : ℕ)
    [NeZero m] (K : Type*) [Field K] :
    (O.subdivideHomologyEquiv hconn m K).toLinearMap = O.subdivideHomologyEmbed m K := rfl

/-- Evaluation of `O.subdivideHomologyEquiv hconn m K` coincides with
`O.subdivideHomologyEmbed m K`. -/
@[simp, grind =]
lemma subdivideHomologyEquiv_apply [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected) (m : ℕ)
    [NeZero m] (K : Type*) [Field K] (α : O.Homology1 K) :
    O.subdivideHomologyEquiv hconn m K α = O.subdivideHomologyEmbed m K α := rfl

/-- Evaluation of `(O.subdivideHomologyEquiv hconn m K).symm` coincides with
`O.subdivideHomologyCollapse m K`. -/
@[simp, grind =]
lemma subdivideHomologyEquiv_symm_apply [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    (m : ℕ) [NeZero m] (K : Type*) [Field K] (β : (O.subdivide m).Homology1 K) :
    (O.subdivideHomologyEquiv hconn m K).symm β = O.subdivideHomologyCollapse m K β := rfl

/-- `O.subdivideHomologyEquiv hconn m K` preserves the algebraic intersection form. -/
theorem intersectionForm_subdivideHomologyEquiv [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K] (α β : O.Homology1 K) :
    (O.subdivide m).intersectionForm K (O.subdivideHomologyEquiv hconn m K α)
        (O.subdivideHomologyEquiv hconn m K β) =
      O.intersectionForm K α β :=
  O.intersectionForm_subdivideHomologyEmbed m K α β

/-- Over a characteristic-zero field $K$, `subdivideHomologyEquiv` maps
`O.zeroHolonomySubmodule K` onto `(O.subdivide m).zeroHolonomySubmodule K`. -/
@[simp, grind =]
theorem map_zeroHolonomySubmodule_subdivideHomologyEquiv [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K] :
    (O.zeroHolonomySubmodule K).map (O.subdivideHomologyEquiv hconn m K).toLinearMap =
      (O.subdivide m).zeroHolonomySubmodule K := by
  ext β
  rw [Submodule.mem_map_equiv]
  have hβ := O.mem_zeroHolonomySubmodule_subdivideHomologyEmbed_iff m K
    (O.subdivideHomologyCollapse m K β)
  rw [O.subdivideHomologyEmbed_subdivideHomologyCollapse_apply hconn m K β] at hβ
  exact hβ.symm

/-- Canonical symplectic $K$-linear isomorphism
$H_1^{(0)}(O; K) \simeq_K H_1^{(0)}(O^{(m)}; K)$ induced by `subdivideHomologyEquiv` over any
characteristic-zero field $K$. -/
noncomputable def subdivideZeroHolonomyEquiv [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K] :
    O.zeroHolonomySubmodule K ≃ₗ[K] (O.subdivide m).zeroHolonomySubmodule K :=
  ((O.subdivideHomologyEquiv hconn m K).submoduleMap (O.zeroHolonomySubmodule K)).trans
    (LinearEquiv.ofEq _ _ (O.map_zeroHolonomySubmodule_subdivideHomologyEquiv hconn m K))

/-- Definitional unfolding of `Origami.subdivideZeroHolonomyEquiv`. -/
lemma subdivideZeroHolonomyEquiv_def [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K] :
    O.subdivideZeroHolonomyEquiv hconn m K =
      ((O.subdivideHomologyEquiv hconn m K).submoduleMap (O.zeroHolonomySubmodule K)).trans
        (LinearEquiv.ofEq _ _
          (O.map_zeroHolonomySubmodule_subdivideHomologyEquiv hconn m K)) := rfl

/-- Ambient homology value of `O.subdivideZeroHolonomyEquiv hconn m K α`. -/
@[simp, grind =]
lemma coe_subdivideZeroHolonomyEquiv_apply [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K] (α : O.zeroHolonomySubmodule K) :
    (O.subdivideZeroHolonomyEquiv hconn m K α : (O.subdivide m).Homology1 K) =
      O.subdivideHomologyEmbed m K α.1 := rfl

/-- Ambient homology value of `(O.subdivideZeroHolonomyEquiv hconn m K).symm β`. -/
@[simp, grind =]
lemma coe_subdivideZeroHolonomyEquiv_symm_apply [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K]
    (β : (O.subdivide m).zeroHolonomySubmodule K) :
    ((O.subdivideZeroHolonomyEquiv hconn m K).symm β : O.Homology1 K) =
      O.subdivideHomologyCollapse m K β.1 := rfl

/-- `O.subdivideZeroHolonomyEquiv hconn m K` preserves the restricted algebraic intersection form
on zero-holonomy submodules. -/
theorem intersectionForm_restrict_subdivideZeroHolonomyEquiv [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K]
    (α β : O.zeroHolonomySubmodule K) :
    ((O.subdivide m).intersectionForm K).restrict ((O.subdivide m).zeroHolonomySubmodule K)
        (O.subdivideZeroHolonomyEquiv hconn m K α)
        (O.subdivideZeroHolonomyEquiv hconn m K β) =
      (O.intersectionForm K).restrict (O.zeroHolonomySubmodule K) α β :=
  O.intersectionForm_subdivideHomologyEmbed m K α.1 β.1

/-- Convenience form of `subdivideHomologyEquiv` under an explicit positivity hypothesis `0 < m`. -/
noncomputable def subdivideHomologyEquivOfPos [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] :
    O.Homology1 K ≃ₗ[K] (O.subdivide m).Homology1 K :=
  @subdivideHomologyEquiv Sq _ O hconn m ⟨Nat.ne_of_gt hm⟩ K _

/-- Definitional unfolding of `Origami.subdivideHomologyEquivOfPos`. -/
lemma subdivideHomologyEquivOfPos_def [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] :
    O.subdivideHomologyEquivOfPos hconn hm K =
      @subdivideHomologyEquiv Sq _ O hconn m ⟨Nat.ne_of_gt hm⟩ K _ := rfl

/-- Evaluation of `O.subdivideHomologyEquivOfPos hconn hm K`. -/
@[simp, grind =]
lemma subdivideHomologyEquivOfPos_apply [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] (α : O.Homology1 K) :
    O.subdivideHomologyEquivOfPos hconn hm K α =
      @subdivideHomologyEmbed Sq O m ⟨Nat.ne_of_gt hm⟩ K _ α := rfl

/-- Evaluation of `(O.subdivideHomologyEquivOfPos hconn hm K).symm`. -/
@[simp, grind =]
lemma subdivideHomologyEquivOfPos_symm_apply [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] (β : (O.subdivide m).Homology1 K) :
    (O.subdivideHomologyEquivOfPos hconn hm K).symm β =
      O.subdivideHomologyCollapse m K β := rfl

/-- Convenience form of `subdivideZeroHolonomyEquiv` under an explicit positivity hypothesis
`0 < m`. -/
noncomputable def subdivideZeroHolonomyEquivOfPos [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] [CharZero K] :
    O.zeroHolonomySubmodule K ≃ₗ[K] (O.subdivide m).zeroHolonomySubmodule K :=
  @subdivideZeroHolonomyEquiv Sq _ O hconn m ⟨Nat.ne_of_gt hm⟩ K _ _

/-- Definitional unfolding of `Origami.subdivideZeroHolonomyEquivOfPos`. -/
lemma subdivideZeroHolonomyEquivOfPos_def [Finite Sq] (O : Origami Sq) (hconn : O.IsConnected)
    {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] [CharZero K] :
    O.subdivideZeroHolonomyEquivOfPos hconn hm K =
      @subdivideZeroHolonomyEquiv Sq _ O hconn m ⟨Nat.ne_of_gt hm⟩ K _ _ := rfl

/-- Ambient homology value of `O.subdivideZeroHolonomyEquivOfPos hconn hm K α`. -/
@[simp, grind =]
lemma coe_subdivideZeroHolonomyEquivOfPos_apply [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] [CharZero K]
    (α : O.zeroHolonomySubmodule K) :
    (O.subdivideZeroHolonomyEquivOfPos hconn hm K α : (O.subdivide m).Homology1 K) =
      @subdivideHomologyEmbed Sq O m ⟨Nat.ne_of_gt hm⟩ K _ α.1 := rfl

/-- Ambient homology value of `(O.subdivideZeroHolonomyEquivOfPos hconn hm K).symm β`. -/
@[simp, grind =]
lemma coe_subdivideZeroHolonomyEquivOfPos_symm_apply [Finite Sq] (O : Origami Sq)
    (hconn : O.IsConnected) {m : ℕ} (hm : 0 < m) (K : Type*) [Field K] [CharZero K]
    (β : (O.subdivide m).zeroHolonomySubmodule K) :
    ((O.subdivideZeroHolonomyEquivOfPos hconn hm K).symm β : O.Homology1 K) =
      O.subdivideHomologyCollapse m K β.1 := rfl

/-- An origami covering $p : O_1 \to O_2$ induces an origami covering
$(a, i, j) \mapsto (p(a), i, j)$ from `O₁.subdivide m` to `O₂.subdivide m`. -/
theorem IsCovering.subdivide {Sq₁ Sq₂ : Type*} {O₁ : Origami Sq₁} {O₂ : Origami Sq₂}
    {p : Sq₁ → Sq₂} (hp : IsCovering O₁ O₂ p) (m : ℕ) :
    IsCovering (O₁.subdivide m) (O₂.subdivide m) (Prod.map p _root_.id) := by
  rw [isCovering_iff]
  refine ⟨fun ⟨a, i, j⟩ ↦ ?_, fun ⟨a, i, j⟩ ↦ ?_⟩
  · simp only [subdivide_σa_apply, Prod.map_apply, _root_.id_eq]
    by_cases hj : j + 1 = 0 <;> simp [hj, hp.map_σa]
  · simp only [subdivide_σb_apply, Prod.map_apply, _root_.id_eq]
    by_cases hi : i + 1 = 0 <;> simp [hi, hp.map_σb]

/-- `subdivideHomologyEmbed` commutes naturally with `IsCovering.homologyPushforward`. -/
theorem IsCovering.subdivideHomologyEmbed_comp_homologyPushforward {Sq₁ Sq₂ : Type*}
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (m : ℕ) [NeZero m] (R : Type*) [CommRing R] :
    (O₂.subdivideHomologyEmbed m R).comp (hp.homologyPushforward R) =
      ((hp.subdivide m).homologyPushforward R).comp (O₁.subdivideHomologyEmbed m R) := by
  have hchain : (O₂.subdivideChainEmbed m R).comp (O₁.chain1Pushforward O₂ p R) =
      ((O₁.subdivide m).chain1Pushforward (O₂.subdivide m) (Prod.map p _root_.id) R).comp
        (O₁.subdivideChainEmbed m R) := by
    refine Finsupp.lhom_ext' fun ⟨a, d⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl <;> simp [map_sum]
  refine O₁.homology_hom_ext R fun z ↦ ?_
  simp only [LinearMap.comp_apply, IsCovering.homologyPushforward_homologyMk,
    subdivideHomologyEmbed_homologyMk]
  congr 1; ext1
  exact LinearMap.congr_fun hchain z.1

/-- `subdivideHomologyCollapse` commutes naturally with `IsCovering.homologyPushforward`. -/
theorem IsCovering.subdivideHomologyCollapse_comp_homologyPushforward {Sq₁ Sq₂ : Type*}
    {O₁ : Origami Sq₁} {O₂ : Origami Sq₂} {p : Sq₁ → Sq₂}
    (hp : IsCovering O₁ O₂ p) (m : ℕ) (R : Type*) [CommRing R] :
    (hp.homologyPushforward R).comp (O₁.subdivideHomologyCollapse m R) =
      (O₂.subdivideHomologyCollapse m R).comp ((hp.subdivide m).homologyPushforward R) := by
  have hchain : (O₁.chain1Pushforward O₂ p R).comp (O₁.subdivideChainCollapse m R) =
      (O₂.subdivideChainCollapse m R).comp
        ((O₁.subdivide m).chain1Pushforward (O₂.subdivide m) (Prod.map p _root_.id) R) := by
    refine Finsupp.lhom_ext' fun ⟨⟨a, i, j⟩, d⟩ ↦ LinearMap.ext fun r ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
    · by_cases hj : j = -1 <;> simp [hj]
    · by_cases hi : i = -1 <;> simp [hi]
  refine (O₁.subdivide m).homology_hom_ext R fun z ↦ ?_
  simp only [LinearMap.comp_apply, subdivideHomologyCollapse_homologyMk,
    IsCovering.homologyPushforward_homologyMk]
  congr 1; ext1
  exact LinearMap.congr_fun hchain z.1

end SubdivisionHomologyEquiv

end Origami

end Dynamics
