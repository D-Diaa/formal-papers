module

public import PaperLib.Algebra.ClusterScattering.InitialWall
public import PaperLib.Algebra.ClusterScattering.WallNeighborhood
public import PaperLib.Algebra.ClusterScattering.ChamberCoboundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence and Uniqueness of the Formal Cluster Scattering Diagram

This module constructs the canonical consistent cluster scattering diagram
`canonicalDiagram hB₀ hU L` at every truncation degree `L : ℕ` for any unimodular
skew-symmetrizable exchange matrix `B₀ : Matrix I I ℤ` (`hB₀ : B₀.IsSkewSymmetrizer d`,
`hU : IsUnit B₀.det`):

- `ScatteringDiagram hB₀ hU L`: chamber-indexed assignment `eval : Chamber (primVecs I L) d →
  ScatteringGroup B₀ d L` normalized at `posChamber`, with ray-supported wall-crossings across
  every adjacent chamber pair and prescribed incoming data (`initWallElem` on coordinate walls
  `e_k`, `1` on all other walls) at every `NearNeg` pair.
- `ScatteringDiagram.trunc`: degree truncation from `L + 1` to `L` compatible with `truncHom`.
- `ScatteringDiagram.unique`: uniqueness of `ScatteringDiagram hB₀ hU L` by induction on `L`.
- `ScatteringDiagram.exists`: inductive construction of `ScatteringDiagram hB₀ hU L` using the
  cone coboundary theorem (`exists_coboundary_on_cone`) on the two half-spaces `H_{a₀}^±` and
  incoming wall matching via `nearNeg_orth_paths`.

## Main declarations

- `TauCeti.primVecs_isPrimVec`, `TauCeti.primVecs_ne_zero`, `TauCeti.chamber_restrict_surj`,
  `TauCeti.truncHom_eq_one_of_mem_raySubgroup_of_gt`, `TauCeti.truncHom_mem_raySubgroup`,
  `TauCeti.liftSection_mem_raySubgroup`, `TauCeti.mem_kernelSubgroup_of_mem_raySubgroup`,
  `TauCeti.mem_offOrthSubgroup_of_mem_raySubgroup`, `TauCeti.adjacent_restrictChamber`,
  `TauCeti.nearNeg_restrictChamber`, `TauCeti.nearNeg_crossing_eq`: primitive wall, subgroup,
  chamber-restriction, and incoming wall-crossing invariance helpers.
- `TauCeti.ScatteringDiagram`, `TauCeti.ScatteringDiagram.eval_posChamber`,
  `TauCeti.ScatteringDiagram.wall_mem_symm`, `TauCeti.truncHom_eval_eq_of_restrict_eq`,
  `TauCeti.ScatteringDiagram.trunc`, `TauCeti.ScatteringDiagram.truncHom_eval`: consistent
  cluster scattering diagram structure and degree truncation compatibility.
- `TauCeti.ScatteringDiagram.unique`, `TauCeti.ScatteringDiagram.exists`: uniqueness and
  inductive existence of `ScatteringDiagram hB₀ hU L` at every degree `L`.
- `TauCeti.canonicalDiagram`, `TauCeti.eq_canonicalDiagram`, `TauCeti.truncHom_canonicalDiagram`:
  canonical degree-`L` cluster scattering diagram and truncation compatibility.
- `TauCeti.ScatteringDiagram.exists_eval_ne`, `TauCeti.ScatteringDiagram.exists_eval_ne_one`,
  `TauCeti.exists_nontrivial_canonicalDiagram_fin_two`: non-vacuity and nontriviality witnesses.
-/

@[expose] public section

namespace TauCeti

section ScatteringDiagramSection

/-! ### 1. Auxiliary Lemmas on Primitive Walls, Subgroups, and Chamber Restriction -/

/-- Every vector in `primVecs I L` is primitive. -/
theorem primVecs_isPrimVec {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} :
    ∀ a ∈ primVecs I L, IsPrimVec a :=
  fun _ ha ↦ (mem_primVecs.mp ha).2

/-- Every vector in `primVecs I L` is nonzero. -/
theorem primVecs_ne_zero {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} :
    ∀ a ∈ primVecs I L, a ≠ 0 :=
  fun _ ha ↦ (mem_primVecs.mp ha).2.1

/-- Surjectivity of chamber restriction `restrictChamber hsub` for `A₁ ⊆ A₂` when every vector in
`A₂` is nonzero and all weights `d i` are positive. -/
theorem chamber_restrict_surj {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    (hd : ∀ i, 0 < d i) (hsub : A₁ ⊆ A₂) (hA₂ : ∀ a ∈ A₂, a ≠ 0)
    (σ : Chamber A₁ d) :
    ∃ σ' : Chamber A₂ d, restrictChamber hsub σ' = σ := by
  classical
  obtain ⟨q, hq⟩ := exists_point_inChamber σ
  let P : Finset (I → ℚ) := A₁.image (fun a ↦ if σ.sign a then toRatVec a else -toRatVec a)
  let T : Finset (I → ℚ) := A₂.image toRatVec
  have hP : ∀ p ∈ P, 0 < weightedDotQ d p q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have hqa := hq a ha
    cases hs : σ.sign a
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hqa ⊢
      rw [weightedDotQ_neg_left]; exact neg_pos.mpr hqa
    · simp only [hs, ↓reduceIte] at hqa ⊢; exact hqa
  have hT : ∀ t ∈ T, t ≠ 0 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    exact toRatVec_ne_zero (hA₂ a ha)
  obtain ⟨q', hq'P, hq'T⟩ := exists_small_perturb hd q P T hP hT
  have hq'_ne : ∀ a ∈ A₂, dotQ d a q' ≠ 0 :=
    fun a ha ↦ hq'T (toRatVec a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  refine ⟨chamberOfPoint A₂ d hq'_ne, ?_⟩
  ext a ha
  rw [restrictChamber_sign hsub _ ha, chamberOfPoint_sign hq'_ne (hsub ha)]
  have hp := hq'P _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  cases hs : σ.sign a
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp
    rw [weightedDotQ_neg_left] at hp
    have hneg : dotQ d a q' < 0 := by
      change weightedDotQ d (toRatVec a) q' < 0; linarith
    simp [not_lt.mpr hneg.le]
  · simp only [hs, ↓reduceIte] at hp
    have hpos : 0 < dotQ d a q' := hp
    simp [hpos]

/-- Truncating an element of `raySubgroup hB₀ hU a` with `L < expDeg a` to degree `L` yields `1`. -/
theorem truncHom_eq_one_of_mem_raySubgroup_of_gt {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {a : I → ℕ} (ha : L < expDeg a) {g : ScatteringGroup B₀ d (L + 1)}
    (hg : g ∈ raySubgroup hB₀ hU a) :
    truncHom B₀ d L g = 1 := by
  have h0 : logMap (truncHom B₀ d L g) = 0 := by
    rw [logMap_truncHom hB₀ hU]
    ext n
    rw [truncLie_coeff, ScatteringLie.zero_coeff]
    split_ifs with hL
    · by_contra hne
      obtain ⟨r, rfl⟩ := hg n hne
      have hr : r ≠ 0 := by
        intro hr0; rw [hr0, zero_smul] at hne; exact hne (logMap g).coeff_zero
      have hdeg : expDeg (r • a) = r * expDeg a := by
        simp only [expDeg_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      have : expDeg a ≤ r * expDeg a := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr)
      omega
    · rfl
  rw [← expMap_logMap hB₀ hU (truncHom B₀ d L g), h0, expMap_zero]

/-- Degree truncation `truncHom B₀ d L` preserves membership in `raySubgroup a`. -/
theorem truncHom_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {a : I → ℕ} {g : ScatteringGroup B₀ d (L + 1)}
    (hg : g ∈ raySubgroup hB₀ hU a) :
    truncHom B₀ d L g ∈ raySubgroup hB₀ hU a := by
  intro n hne
  rw [logMap_truncHom hB₀ hU, truncLie_coeff] at hne
  split_ifs at hne with hL
  · exact hg n hne
  · exact absurd rfl hne

/-- The Lie-section lift `liftSection hB₀ hU` preserves membership in `raySubgroup a`. -/
theorem liftSection_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {a : I → ℕ} {g : ScatteringGroup B₀ d L}
    (hg : g ∈ raySubgroup hB₀ hU a) :
    liftSection hB₀ hU g ∈ raySubgroup hB₀ hU a := by
  intro n hne
  rw [logMap_liftSection, liftLie_coeff] at hne
  exact hg n hne

/-- If `dotQ d a v = 0`, then `raySubgroup hB₀ hU a` is contained in `kernelSubgroup hB₀ hU v`. -/
theorem mem_kernelSubgroup_of_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {a : I → ℕ} {v : I → ℚ} (hdot : dotQ d a v = 0)
    {g : ScatteringGroup B₀ d L} (hg : g ∈ raySubgroup hB₀ hU a) :
    g ∈ kernelSubgroup hB₀ hU v := by
  intro n hne
  obtain ⟨r, rfl⟩ := hg n hne
  have hcast : (fun i ↦ (((r • a) i : ℕ) : ℚ)) = (r : ℚ) • toRatVec a := by
    ext i; simp [toRatVec_apply]
  rw [hcast, weightedDotQ_smul_left]
  change (r : ℚ) * dotQ d a v = 0
  rw [hdot, mul_zero]

/-- Any element of `raySubgroup hB₀ hU b` lies in `offOrthSubgroup hB₀ hU a₀` when `a₀, b` are
distinct primitive vectors with vanishing skew form. -/
theorem mem_offOrthSubgroup_of_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {a₀ b : I → ℕ} (ha₀ : IsPrimVec a₀) (hb : IsPrimVec b) (hne : b ≠ a₀)
    (horth : scSkewForm B₀ d (toIntVec a₀) (toIntVec b) = 0)
    {g : ScatteringGroup B₀ d L} (hg : g ∈ raySubgroup hB₀ hU b) :
    g ∈ offOrthSubgroup hB₀ hU a₀ := by
  intro n hgn
  obtain ⟨r, rfl⟩ := hg n hgn
  have hr : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    rw [hr0, zero_smul] at hgn
    exact hgn (logMap g).coeff_zero
  refine ⟨?_, fun r' hr' ↦ ?_⟩
  · have hv : toIntVec (r • b) = (r : ℤ) • toIntVec b := by ext i; simp [toIntVec_apply]
    rw [hv, scSkewForm_smul_right, horth, mul_zero]
  · exact hne (primVec_unique hb ha₀ hr hr').1

/-- Restricting an `a`-adjacent chamber pair from `A₂` to `A₁ ⊆ A₂` preserves `a`-adjacency
when `a ∈ A₁` and collapses the chambers when `a ∉ A₁`. -/
theorem adjacent_restrictChamber {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    (hsub : A₁ ⊆ A₂) {a : I → ℕ} {σ₁ σ₂ : Chamber A₂ d}
    (hadj : Adjacent A₂ d a σ₁ σ₂) :
    (a ∈ A₁ → Adjacent A₁ d a (restrictChamber hsub σ₁) (restrictChamber hsub σ₂)) ∧
    (a ∉ A₁ → restrictChamber hsub σ₁ = restrictChamber hsub σ₂) := by
  constructor
  · intro ha
    refine ⟨ha, ?_, ?_, fun b hb hne ↦ ?_⟩
    · rw [restrictChamber_sign hsub _ ha]; exact hadj.2.1
    · rw [restrictChamber_sign hsub _ ha]; exact hadj.2.2.1
    · rw [restrictChamber_sign hsub _ hb, restrictChamber_sign hsub _ hb]
      exact hadj.2.2.2 b (hsub hb) hne
  · intro hna
    ext b hb
    rw [restrictChamber_sign hsub _ hb, restrictChamber_sign hsub _ hb]
    exact hadj.2.2.2 b (hsub hb) (fun heq ↦ hna (heq ▸ hb))

/-- Chamber restriction `restrictChamber hsub` preserves `NearNeg` across any wall `a ∈ A₁`. -/
theorem nearNeg_restrictChamber {I : Type*} [Fintype I] {A₁ A₂ : Finset (I → ℕ)} {d : I → ℤ}
    {B₀ : Matrix I I ℤ} (hsub : A₁ ⊆ A₂) {a : I → ℕ} (ha : a ∈ A₁)
    {σ₁ σ₂ : Chamber A₂ d} (hnn : NearNeg A₂ d B₀ a σ₁ σ₂) :
    NearNeg A₁ d B₀ a (restrictChamber hsub σ₁) (restrictChamber hsub σ₂) := by
  refine ⟨(adjacent_restrictChamber hsub hnn.1).1 ha, fun b hb hne ↦ ?_⟩
  rw [restrictChamber_sign hsub _ hb]
  exact hnn.2 b (hsub hb) hne

/-- Any chamber map `eval` whose adjacent wall-crossings lie in `raySubgroup` assigns the exact
same crossing element to all `NearNeg` pairs across a fixed wall `a₀`. -/
theorem nearNeg_crossing_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (eval : Chamber (primVecs I L) d → ScatteringGroup B₀ d L)
    (hwall : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d},
      Adjacent (primVecs I L) d a σ₁ σ₂ →
      (eval σ₁)⁻¹ * eval σ₂ ∈ raySubgroup hB₀ hU a)
    {a₀ : I → ℕ} {σ₁ σ₂ τ₁ τ₂ : Chamber (primVecs I L) d}
    (hσ : NearNeg (primVecs I L) d B₀ a₀ σ₁ σ₂)
    (hτ : NearNeg (primVecs I L) d B₀ a₀ τ₁ τ₂) :
    (eval σ₁)⁻¹ * eval σ₂ = (eval τ₁)⁻¹ * eval τ₂ := by
  have hwall_symm : ∀ {a : I → ℕ} {x y : Chamber (primVecs I L) d},
      AdjacentSymm (primVecs I L) d a x y →
      (eval x)⁻¹ * eval y ∈ raySubgroup hB₀ hU a := by
    intro a x y h
    rcases h with h | h
    · exact hwall h
    · have hinv := (raySubgroup hB₀ hU a).inv_mem (hwall h)
      simpa [mul_inv_rev] using hinv
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩ := nearNeg_orth_paths hB₀ primVecs_isPrimVec hσ hτ
  have hpath_off : ∀ {C : Finset (I → ℚ)} {x y : Chamber (primVecs I L) d}
      (p : ChamberPath (primVecs I L) d C x y),
      (∀ b ∈ pathWalls p, b ≠ a₀ ∧ scSkewForm B₀ d (toIntVec a₀) (toIntVec b) = 0) →
      (eval x)⁻¹ * eval y ∈ offOrthSubgroup hB₀ hU a₀ := by
    intro C x y p hp
    rw [← pathProd_telescoping eval p]
    induction p with
    | nil _ _ => exact (offOrthSubgroup hB₀ hU a₀).one_mem
    | cons h₁ hadj rest ih =>
      simp only [pathProd_cons]
      rename_i _ _ _ b
      have hb_prop := hp b (List.mem_cons_self ..)
      have hbA : b ∈ primVecs I L := adjacentSymm_mem hadj
      have hstep : (eval _)⁻¹ * eval _ ∈ offOrthSubgroup hB₀ hU a₀ :=
        mem_offOrthSubgroup_of_mem_raySubgroup hB₀ hU
          (primVecs_isPrimVec a₀ hσ.1.1) (primVecs_isPrimVec b hbA) hb_prop.1 hb_prop.2
          (hwall_symm hadj)
      exact (offOrthSubgroup hB₀ hU a₀).mul_mem hstep
        (ih fun c hc ↦ hp c (List.mem_cons_of_mem b hc))
  have hh₁ : (eval σ₁)⁻¹ * eval τ₁ ∈ offOrthSubgroup hB₀ hU a₀ := hpath_off p₁ hp₁
  have hh₂ : (eval σ₂)⁻¹ * eval τ₂ ∈ offOrthSubgroup hB₀ hU a₀ := hpath_off p₂ hp₂
  have hsq : ((eval σ₁)⁻¹ * eval σ₂) * ((eval σ₂)⁻¹ * eval τ₂) =
      ((eval σ₁)⁻¹ * eval τ₁) * ((eval τ₁)⁻¹ * eval τ₂) := by
    group
  exact raySubgroup_eq_of_offOrth_conj hB₀ hU a₀ (hwall hσ.1) (hwall hτ.1) hh₂ hh₁ hsq

/-! ### 2. Structure and Degree Truncation of Scattering Diagrams -/

/-- A consistent formal cluster scattering diagram of truncation degree `L` for `(B₀, d)`. -/
@[ext] structure ScatteringDiagram {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) where
  /-- Chamber-to-group assignment normalized at `posChamber`. -/
  eval : Chamber (primVecs I L) d → ScatteringGroup B₀ d L
  /-- Normalization on the positive orthant chamber. -/
  eval_pos : eval (posChamber (primVecs I L) d hB₀.pos primVecs_ne_zero) = 1
  /-- Wall-crossing across every wall `a` lies in `raySubgroup a`. -/
  wall_mem : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d},
    Adjacent (primVecs I L) d a σ₁ σ₂ →
    (eval σ₁)⁻¹ * eval σ₂ ∈ raySubgroup hB₀ hU a
  /-- Incoming wall-crossing on every coordinate wall `e_k` equals `initWallElem`. -/
  incoming_init : ∀ {k : I} {σ₁ σ₂ : Chamber (primVecs I L) d},
    NearNeg (primVecs I L) d B₀ (Pi.single k 1) σ₁ σ₂ →
    (eval σ₁)⁻¹ * eval σ₂ = initWallElem hB₀ hU L k
  /-- Incoming wall-crossing on every non-coordinate wall is trivial (`1`). -/
  incoming_other : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d},
    (∀ k : I, a ≠ Pi.single k 1) →
    NearNeg (primVecs I L) d B₀ a σ₁ σ₂ →
    (eval σ₁)⁻¹ * eval σ₂ = 1

/-- Evaluation of a scattering diagram at `posChamber` equals `1`. -/
@[simp] theorem ScatteringDiagram.eval_posChamber {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) :
    D.eval (posChamber (primVecs I L) d hB₀.pos primVecs_ne_zero) = 1 :=
  D.eval_pos

/-- Symmetric wall-crossing membership for `AdjacentSymm` chamber pairs. -/
theorem ScatteringDiagram.wall_mem_symm {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d}
    (h : AdjacentSymm (primVecs I L) d a σ₁ σ₂) :
    (D.eval σ₁)⁻¹ * D.eval σ₂ ∈ raySubgroup hB₀ hU a := by
  rcases h with h | h
  · exact D.wall_mem h
  · have hinv := (raySubgroup hB₀ hU a).inv_mem (D.wall_mem h)
    simpa [mul_inv_rev] using hinv

/-- Chambers with the same restriction to `primVecs I L` have equal `truncHom` images under any
degree-`(L + 1)` scattering diagram. -/
theorem truncHom_eval_eq_of_restrict_eq {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU (L + 1)) {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d}
    (heq : restrictChamber (primVecs_mono (Nat.le_succ L)) σ₁ =
      restrictChamber (primVecs_mono (Nat.le_succ L)) σ₂) :
    truncHom B₀ d L (D.eval σ₁) = truncHom B₀ d L (D.eval σ₂) := by
  classical
  set hsub := primVecs_mono (I := I) (Nat.le_succ L)
  set σ := restrictChamber hsub σ₁
  let C : Finset (I → ℚ) :=
    (primVecs I L).image (fun a ↦ if σ.sign a then toRatVec a else -toRatVec a)
  have hIn : ∀ τ : Chamber (primVecs I (L + 1)) d, restrictChamber hsub τ = σ →
      InCone (primVecs I (L + 1)) d C τ := by
    intro τ hτ
    obtain ⟨q, hq⟩ := exists_point_inChamber τ
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
    have hsig : τ.sign a = σ.sign a := by
      rw [← hτ, restrictChamber_sign hsub τ ha]
    have hqa := hq a (hsub ha)
    rw [hsig] at hqa
    cases hs : σ.sign a
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hqa ⊢
      rw [weightedDotQ_neg_left]; exact neg_pos.mpr hqa
    · simp only [hs, ↓reduceIte] at hqa ⊢; exact hqa
  obtain ⟨p, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec
    (hIn σ₁ rfl) (hIn σ₂ heq.symm)
  suffices h : truncHom B₀ d L ((D.eval σ₁)⁻¹ * D.eval σ₂) = 1 by
    rw [map_mul, map_inv, inv_mul_eq_one] at h; exact h
  rw [← pathProd_telescoping D.eval p]
  have hprod : ∀ {x y : Chamber (primVecs I (L + 1)) d}
      (q : ChamberPath (primVecs I (L + 1)) d C x y),
      truncHom B₀ d L (pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) q) = 1 := by
    intro x y q
    induction q with
    | nil _ _ => exact map_one _
    | cons h₁ hadj rest ih =>
      rename_i u v _ b
      rw [pathProd_cons, map_mul, ih, mul_one]
      have hbA : b ∈ primVecs I (L + 1) := adjacentSymm_mem hadj
      have hb_not_L : b ∉ primVecs I L := by
        intro hbL
        obtain ⟨q₁, hq₁, hc₁⟩ := h₁
        obtain ⟨q₂, hq₂, hc₂⟩ := rest.start_inCone
        have hp₁ := hc₁ _ (Finset.mem_image.mpr ⟨b, hbL, rfl⟩)
        have hp₂ := hc₂ _ (Finset.mem_image.mpr ⟨b, hbL, rfl⟩)
        have hs_eq : u.sign b = v.sign b := by
          have hb₁ := hq₁ b (hsub hbL)
          have hb₂ := hq₂ b (hsub hbL)
          cases hs : σ.sign b
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂
            rw [weightedDotQ_neg_left] at hp₁ hp₂
            have h1 : dotQ d b q₁ < 0 := by change weightedDotQ d (toRatVec b) q₁ < 0; linarith
            have h2 : dotQ d b q₂ < 0 := by change weightedDotQ d (toRatVec b) q₂ < 0; linarith
            have hu : u.sign b = false := by
              cases hu' : u.sign b
              · rfl
              · simp only [hu', ↓reduceIte] at hb₁; linarith
            have hv : v.sign b = false := by
              cases hv' : v.sign b
              · rfl
              · simp only [hv', ↓reduceIte] at hb₂; linarith
            rw [hu, hv]
          · simp only [hs, ↓reduceIte] at hp₁ hp₂
            have h1 : 0 < dotQ d b q₁ := hp₁
            have h2 : 0 < dotQ d b q₂ := hp₂
            have hu : u.sign b = true := by
              cases hu' : u.sign b
              · simp only [hu', Bool.false_eq_true, ↓reduceIte] at hb₁; linarith
              · rfl
            have hv : v.sign b = true := by
              cases hv' : v.sign b
              · simp only [hv', Bool.false_eq_true, ↓reduceIte] at hb₂; linarith
              · rfl
            rw [hu, hv]
        rcases hadj with h | h <;> (rw [h.2.1, h.2.2.1] at hs_eq; exact Bool.noConfusion hs_eq)
      have hgt : L < expDeg b := by
        by_contra hle
        exact hb_not_L (mem_primVecs.mpr ⟨Nat.le_of_not_lt hle, primVecs_isPrimVec b hbA⟩)
      exact truncHom_eq_one_of_mem_raySubgroup_of_gt hB₀ hU hgt (D.wall_mem_symm hadj)
  exact hprod p

/-- Truncate a degree-`(L + 1)` scattering diagram down to degree `L`. -/
noncomputable def ScatteringDiagram.trunc {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU (L + 1)) : ScatteringDiagram hB₀ hU L := by
  classical
  set hsub := primVecs_mono (I := I) (Nat.le_succ L)
  let liftCh : Chamber (primVecs I L) d → Chamber (primVecs I (L + 1)) d :=
    fun σ ↦ Classical.choose (chamber_restrict_surj hB₀.pos hsub primVecs_ne_zero σ)
  have hlift : ∀ σ, restrictChamber hsub (liftCh σ) = σ :=
    fun σ ↦ Classical.choose_spec (chamber_restrict_surj hB₀.pos hsub primVecs_ne_zero σ)
  let ev : Chamber (primVecs I L) d → ScatteringGroup B₀ d L :=
    fun σ ↦ truncHom B₀ d L (D.eval (liftCh σ))
  have hev_eq : ∀ σ' : Chamber (primVecs I (L + 1)) d,
      ev (restrictChamber hsub σ') = truncHom B₀ d L (D.eval σ') := fun σ' ↦
    truncHom_eval_eq_of_restrict_eq D (hlift (restrictChamber hsub σ'))
  have hwall : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I L) d},
      Adjacent (primVecs I L) d a σ₁ σ₂ →
      (ev σ₁)⁻¹ * ev σ₂ ∈ raySubgroup hB₀ hU a := by
    intro a σ₁ σ₂ hadj
    let C : Finset (I → ℚ) := ((primVecs I L).erase a).image
      (fun b ↦ if σ₁.sign b then toRatVec b else -toRatVec b)
    have hIn : ∀ τ : Chamber (primVecs I (L + 1)) d,
        (∀ b ∈ (primVecs I L).erase a, τ.sign b = σ₁.sign b) →
        InCone (primVecs I (L + 1)) d C τ := by
      intro τ hτ
      obtain ⟨q, hq⟩ := exists_point_inChamber τ
      refine ⟨q, hq, fun c hc ↦ ?_⟩
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
      have hbL : b ∈ primVecs I L := (Finset.mem_erase.mp hb).2
      have hqb := hq b (hsub hbL)
      rw [hτ b hb] at hqb
      cases hs : σ₁.sign b
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hqb ⊢
        rw [weightedDotQ_neg_left]; exact neg_pos.mpr hqb
      · simp only [hs, ↓reduceIte] at hqb ⊢; exact hqb
    have hIn1 : InCone (primVecs I (L + 1)) d C (liftCh σ₁) :=
      hIn (liftCh σ₁) fun b hb ↦ by
        have hbL := (Finset.mem_erase.mp hb).2
        rw [← restrictChamber_sign hsub _ hbL, hlift σ₁]
    have hIn2 : InCone (primVecs I (L + 1)) d C (liftCh σ₂) :=
      hIn (liftCh σ₂) fun b hb ↦ by
        obtain ⟨hne, hbL⟩ := Finset.mem_erase.mp hb
        rw [← restrictChamber_sign hsub _ hbL, hlift σ₂, ← hadj.2.2.2 b hbL hne]
    obtain ⟨p, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec hIn1 hIn2
    have hprod_eq : (ev σ₁)⁻¹ * ev σ₂ =
        truncHom B₀ d L (pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) p) := by
      rw [pathProd_telescoping D.eval p, map_mul, map_inv]
    rw [hprod_eq]
    have hprod : ∀ {x y : Chamber (primVecs I (L + 1)) d}
        (q : ChamberPath (primVecs I (L + 1)) d C x y),
        truncHom B₀ d L (pathProd (fun u v ↦ (D.eval u)⁻¹ * D.eval v) q) ∈
          raySubgroup hB₀ hU a := by
      intro x y q
      induction q with
      | nil _ _ => rw [pathProd_nil, map_one]; exact (raySubgroup hB₀ hU a).one_mem
      | cons h₁ hadj' rest ih =>
        rename_i u v _ b
        rw [pathProd_cons, map_mul]
        refine (raySubgroup hB₀ hU a).mul_mem ?_ ih
        by_cases hba : b = a
        · subst hba; exact truncHom_mem_raySubgroup hB₀ hU (D.wall_mem_symm hadj')
        · have hbA : b ∈ primVecs I (L + 1) := adjacentSymm_mem hadj'
          have hb_not_L : b ∉ primVecs I L := by
            intro hbL
            have hbe : b ∈ (primVecs I L).erase a := Finset.mem_erase.mpr ⟨hba, hbL⟩
            obtain ⟨q₁, hq₁, hc₁⟩ := h₁
            obtain ⟨q₂, hq₂, hc₂⟩ := rest.start_inCone
            have hp₁ := hc₁ _ (Finset.mem_image.mpr ⟨b, hbe, rfl⟩)
            have hp₂ := hc₂ _ (Finset.mem_image.mpr ⟨b, hbe, rfl⟩)
            have hs_eq : u.sign b = v.sign b := by
              have hb₁ := hq₁ b (hsub hbL)
              have hb₂ := hq₂ b (hsub hbL)
              cases hs : σ₁.sign b
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp₁ hp₂
                rw [weightedDotQ_neg_left] at hp₁ hp₂
                have h1 : dotQ d b q₁ < 0 := by change weightedDotQ d (toRatVec b) q₁ < 0; linarith
                have h2 : dotQ d b q₂ < 0 := by change weightedDotQ d (toRatVec b) q₂ < 0; linarith
                have hu : u.sign b = false := by
                  cases hu' : u.sign b
                  · rfl
                  · simp only [hu', ↓reduceIte] at hb₁; linarith
                have hv : v.sign b = false := by
                  cases hv' : v.sign b
                  · rfl
                  · simp only [hv', ↓reduceIte] at hb₂; linarith
                rw [hu, hv]
              · simp only [hs, ↓reduceIte] at hp₁ hp₂
                have h1 : 0 < dotQ d b q₁ := hp₁
                have h2 : 0 < dotQ d b q₂ := hp₂
                have hu : u.sign b = true := by
                  cases hu' : u.sign b
                  · simp only [hu', Bool.false_eq_true, ↓reduceIte] at hb₁; linarith
                  · rfl
                have hv : v.sign b = true := by
                  cases hv' : v.sign b
                  · simp only [hv', Bool.false_eq_true, ↓reduceIte] at hb₂; linarith
                  · rfl
                rw [hu, hv]
            rcases hadj' with h | h <;> (rw [h.2.1, h.2.2.1] at hs_eq; exact Bool.noConfusion hs_eq)
          have hgt : L < expDeg b := by
            by_contra hle
            exact hb_not_L (mem_primVecs.mpr ⟨Nat.le_of_not_lt hle, primVecs_isPrimVec b hbA⟩)
          rw [truncHom_eq_one_of_mem_raySubgroup_of_gt hB₀ hU hgt (D.wall_mem_symm hadj')]
          exact (raySubgroup hB₀ hU a).one_mem
    exact hprod p
  refine ⟨ev, ?_, hwall, ?_, ?_⟩
  · have hpos := hev_eq (posChamber (primVecs I (L + 1)) d hB₀.pos primVecs_ne_zero)
    rw [restrictChamber_posChamber, D.eval_pos, map_one] at hpos
    exact hpos
  · intro k σ₁ σ₂ hnn
    have hkL : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := hnn.1.1
    obtain ⟨τ₁, τ₂, hnn'⟩ := exists_nearNeg hB₀ primVecs_isPrimVec (hsub hkL)
    have hnn_r := nearNeg_restrictChamber hsub hkL hnn'
    rw [nearNeg_crossing_eq hB₀ hU ev hwall hnn hnn_r, hev_eq τ₁, hev_eq τ₂, ← map_inv, ← map_mul,
      D.incoming_init hnn', truncHom_initWallElem]
  · intro a σ₁ σ₂ hnotk hnn
    have haL : a ∈ primVecs I L := hnn.1.1
    obtain ⟨τ₁, τ₂, hnn'⟩ := exists_nearNeg hB₀ primVecs_isPrimVec (hsub haL)
    have hnn_r := nearNeg_restrictChamber hsub haL hnn'
    rw [nearNeg_crossing_eq hB₀ hU ev hwall hnn hnn_r, hev_eq τ₁, hev_eq τ₂, ← map_inv, ← map_mul,
      D.incoming_other hnotk hnn', map_one]

/-- Degree truncation `truncHom B₀ d L` intertwines `D.eval` with `D.trunc.eval` via
`restrictChamber`. -/
theorem ScatteringDiagram.truncHom_eval {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU (L + 1)) (σ : Chamber (primVecs I (L + 1)) d) :
    truncHom B₀ d L (D.eval σ) =
      D.trunc.eval (restrictChamber (primVecs_mono (Nat.le_succ L)) σ) := by
  classical
  symm
  exact truncHom_eval_eq_of_restrict_eq D
    (Classical.choose_spec (chamber_restrict_surj hB₀.pos (primVecs_mono (Nat.le_succ L))
      primVecs_ne_zero (restrictChamber (primVecs_mono (Nat.le_succ L)) σ)))

/-! ### 3. Uniqueness of the Consistent Cluster Scattering Diagram -/

private theorem chamber_inCone_single_sign {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) (σ : Chamber A d) :
    (σ.sign a₀ = true → InCone A d {toRatVec a₀} σ) ∧
    (σ.sign a₀ = false → InCone A d {-toRatVec a₀} σ) := by
  constructor
  · intro hs
    obtain ⟨q, hq⟩ := exists_point_inChamber σ
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton.mp hc]
    have hqa := hq a₀ ha₀
    change 0 < dotQ d a₀ q
    simpa [hs] using hqa
  · intro hs
    obtain ⟨q, hq⟩ := exists_point_inChamber σ
    refine ⟨q, hq, fun c hc ↦ ?_⟩
    rw [Finset.mem_singleton.mp hc, weightedDotQ_neg_left]
    have hqa := hq a₀ ha₀
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hqa
    exact neg_pos.mpr hqa

private theorem pathWalls_not_mem_of_inCone_sign {I : Type*} [Fintype I] {A : Finset (I → ℕ)}
    {d : I → ℤ} {a₀ : I → ℕ} (ha₀ : a₀ ∈ A) {s : Bool} {σ₁ σ₂ : Chamber A d}
    (p : ChamberPath A d {if s then toRatVec a₀ else -toRatVec a₀} σ₁ σ₂) :
    a₀ ∉ pathWalls p := by
  induction p with
  | nil _ _ => simp [pathWalls_nil]
  | cons h₁ hadj rest ih =>
    rename_i u v _ b
    simp only [pathWalls_cons, List.mem_cons, not_or]
    refine ⟨?_, ih⟩
    rintro rfl
    obtain ⟨q₁, hq₁, hc₁⟩ := h₁
    obtain ⟨q₂, hq₂, hc₂⟩ := rest.start_inCone
    have hp₁ := hc₁ _ (Finset.mem_singleton_self _)
    have hp₂ := hc₂ _ (Finset.mem_singleton_self _)
    have hb₁ := hq₁ a₀ ha₀
    have hb₂ := hq₂ a₀ ha₀
    have hsame : u.sign a₀ = v.sign a₀ := by
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left] at hp₁ hp₂
        have h1 : dotQ d a₀ q₁ < 0 := by change weightedDotQ d (toRatVec a₀) q₁ < 0; linarith
        have h2 : dotQ d a₀ q₂ < 0 := by change weightedDotQ d (toRatVec a₀) q₂ < 0; linarith
        have hu : u.sign a₀ = false := by
          cases hu' : u.sign a₀
          · rfl
          · simp only [hu', ↓reduceIte] at hb₁; linarith
        have hv : v.sign a₀ = false := by
          cases hv' : v.sign a₀
          · rfl
          · simp only [hv', ↓reduceIte] at hb₂; linarith
        rw [hu, hv]
      · simp only [↓reduceIte] at hp₁ hp₂
        have h1 : 0 < dotQ d a₀ q₁ := hp₁
        have h2 : 0 < dotQ d a₀ q₂ := hp₂
        have hu : u.sign a₀ = true := by
          cases hu' : u.sign a₀
          · simp only [hu', Bool.false_eq_true, ↓reduceIte] at hb₁; linarith
          · rfl
        have hv : v.sign a₀ = true := by
          cases hv' : v.sign a₀
          · simp only [hv', Bool.false_eq_true, ↓reduceIte] at hb₂; linarith
          · rfl
        rw [hu, hv]
    rcases hadj with h | h <;> (rw [h.2.1, h.2.2.1] at hsame; exact Bool.noConfusion hsame)

/-- Uniqueness of the consistent cluster scattering diagram at every degree `L`. -/
theorem ScatteringDiagram.unique {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det} :
    ∀ {L : ℕ} (D₁ D₂ : ScatteringDiagram hB₀ hU L), D₁ = D₂
  | 0, D₁, D₂ => by
    ext σ
    rw [eq_one_of_deg_zero (D₁.eval σ), eq_one_of_deg_zero (D₂.eval σ)]
  | L + 1, D₁, D₂ => by
    have htr : D₁.trunc = D₂.trunc := ScatteringDiagram.unique D₁.trunc D₂.trunc
    have htr_eval : ∀ σ : Chamber (primVecs I (L + 1)) d,
        truncHom B₀ d L ((D₁.eval σ)⁻¹ * D₂.eval σ) = 1 := fun σ ↦ by
      rw [map_mul, map_inv, D₁.truncHom_eval, D₂.truncHom_eval, htr, inv_mul_cancel]
    let h : Chamber (primVecs I (L + 1)) d → ScatteringGroup B₀ d (L + 1) :=
      fun σ ↦ (D₁.eval σ)⁻¹ * D₂.eval σ
    have h_deg : ∀ σ, h σ = degElem hB₀ hU L (logMap (h σ)).coeff := fun σ ↦
      eq_degElem_of_truncHom_eq_one hB₀ hU (htr_eval σ)
    have h_step : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
        AdjacentSymm (primVecs I (L + 1)) d a σ₁ σ₂ →
        (h σ₁)⁻¹ * h σ₂ ∈ raySubgroup hB₀ hU a := by
      intro a σ₁ σ₂ hadj
      have hcomm : h σ₁ * (D₁.eval σ₁)⁻¹ = (D₁.eval σ₁)⁻¹ * h σ₁ := by
        rw [h_deg σ₁]; exact degElem_mul_comm hB₀ hU _ _
      have hcomm2 : (h σ₁)⁻¹ * (D₁.eval σ₂)⁻¹ = (D₁.eval σ₂)⁻¹ * (h σ₁)⁻¹ := by
        rw [h_deg σ₁, ← degElem_neg]; exact degElem_mul_comm hB₀ hU _ _
      have hrel : (h σ₁)⁻¹ * h σ₂ =
          ((D₁.eval σ₁)⁻¹ * D₁.eval σ₂)⁻¹ * ((D₂.eval σ₁)⁻¹ * D₂.eval σ₂) := by
        have h1 : (D₁.eval σ₁)⁻¹ * D₁.eval σ₂ * ((h σ₁)⁻¹ * h σ₂) =
            (D₂.eval σ₁)⁻¹ * D₂.eval σ₂ := by
          have hinv : (h σ₁)⁻¹ = (D₂.eval σ₁)⁻¹ * D₁.eval σ₁ := by simp [h]
          have hcent : D₁.eval σ₂ * (h σ₁)⁻¹ = (h σ₁)⁻¹ * D₁.eval σ₂ := by
            rw [h_deg σ₁, ← degElem_neg]; exact (degElem_mul_comm hB₀ hU _ _).symm
          calc (D₁.eval σ₁)⁻¹ * D₁.eval σ₂ * ((h σ₁)⁻¹ * h σ₂)
              = (D₁.eval σ₁)⁻¹ * (D₁.eval σ₂ * (h σ₁)⁻¹) * h σ₂ := by group
            _ = (D₁.eval σ₁)⁻¹ * ((h σ₁)⁻¹ * D₁.eval σ₂) * h σ₂ := by rw [hcent]
            _ = ((D₁.eval σ₁)⁻¹ * (h σ₁)⁻¹) * (D₁.eval σ₂ * h σ₂) := by group
            _ = ((h σ₁)⁻¹ * (D₁.eval σ₁)⁻¹) * (D₁.eval σ₂ * h σ₂) := by
                have hc' : (D₁.eval σ₁)⁻¹ * (h σ₁)⁻¹ = (h σ₁)⁻¹ * (D₁.eval σ₁)⁻¹ := by
                  rw [h_deg σ₁, ← degElem_neg]; exact (degElem_mul_comm hB₀ hU _ _).symm
                rw [hc']
            _ = (D₂.eval σ₁)⁻¹ * D₂.eval σ₂ := by
                rw [hinv]; simp only [h]; group
        rw [eq_inv_mul_iff_mul_eq]; exact h1
      rw [hrel]
      exact (raySubgroup hB₀ hU a).mul_mem
        ((raySubgroup hB₀ hU a).inv_mem (D₁.wall_mem_symm hadj)) (D₂.wall_mem_symm hadj)
    have hcoeff_zero : ∀ σ : Chamber (primVecs I (L + 1)) d,
        ∀ n : I → ℕ, expDeg n = L + 1 → (logMap (h σ)).coeff n = 0 := by
      intro σ n hn
      have hn0 : n ≠ 0 := by intro h0; rw [h0, expDeg_zero] at hn; omega
      obtain ⟨a₀, r, ha₀_prim, hr1, rfl, hdeg_a₀⟩ := exists_primVec_of_ne_zero hn0
      have ha₀ : a₀ ∈ primVecs I (L + 1) := mem_primVecs.mpr ⟨by omega, ha₀_prim⟩
      have hconst_step : ∀ {b : I → ℕ} {u v : Chamber (primVecs I (L + 1)) d},
          AdjacentSymm (primVecs I (L + 1)) d b u v → b ≠ a₀ →
          (logMap (h u)).coeff (r • a₀) = (logMap (h v)).coeff (r • a₀) := by
        intro b u v hadj hne
        have hmem := h_step hadj
        have hlog : (logMap ((h u)⁻¹ * h v)).coeff (r • a₀) =
            (logMap (h v)).coeff (r • a₀) - (logMap (h u)).coeff (r • a₀) := by
          conv_lhs => rw [h_deg u, h_deg v, ← degElem_neg, ← degElem_add, logMap_degElem,
            degLie_coeff]
          simp only [hn, ↓reduceIte, Pi.add_apply, Pi.neg_apply, sub_eq_neg_add]
        have h0 : (logMap ((h u)⁻¹ * h v)).coeff (r • a₀) = 0 := by
          by_contra hnz
          obtain ⟨r', hr'⟩ := hmem (r • a₀) hnz
          have hbA : b ∈ primVecs I (L + 1) := adjacentSymm_mem hadj
          exact hne (primVec_unique ha₀_prim (primVecs_isPrimVec b hbA) hr1 hr').1.symm
        linarith
      have hsame_half : ∀ (s : Bool) {u v : Chamber (primVecs I (L + 1)) d},
          u.sign a₀ = s → v.sign a₀ = s →
          (logMap (h u)).coeff (r • a₀) = (logMap (h v)).coeff (r • a₀) := by
        intro s u v hu hv
        have hIn_u : InCone (primVecs I (L + 1)) d
            {if s then toRatVec a₀ else -toRatVec a₀} u := by
          cases s
          · simpa using (chamber_inCone_single_sign ha₀ u).2 hu
          · simpa using (chamber_inCone_single_sign ha₀ u).1 hu
        have hIn_v : InCone (primVecs I (L + 1)) d
            {if s then toRatVec a₀ else -toRatVec a₀} v := by
          cases s
          · simpa using (chamber_inCone_single_sign ha₀ v).2 hv
          · simpa using (chamber_inCone_single_sign ha₀ v).1 hv
        obtain ⟨p, -⟩ := exists_chamberPath_inCone hB₀.pos primVecs_isPrimVec hIn_u hIn_v
        have hnot := pathWalls_not_mem_of_inCone_sign ha₀ p
        clear hIn_u hIn_v hu hv
        induction p with
        | nil _ _ => rfl
        | cons _ hadj rest ih =>
          rename_i _ _ _ b _
          simp only [pathWalls_cons, List.mem_cons, not_or] at hnot
          rw [hconst_step hadj (Ne.symm hnot.1), ih hnot.2]
      obtain ⟨τ₁, τ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec ha₀
      have hcross_eq : (D₁.eval τ₁)⁻¹ * D₁.eval τ₂ = (D₂.eval τ₁)⁻¹ * D₂.eval τ₂ := by
        by_cases hk : ∃ k : I, a₀ = Pi.single k 1
        · rcases hk with ⟨k, rfl⟩
          rw [D₁.incoming_init hnn, D₂.incoming_init hnn]
        · push Not at hk
          rw [D₁.incoming_other hk hnn, D₂.incoming_other hk hnn]
      have hτ_eq : (logMap (h τ₁)).coeff (r • a₀) = (logMap (h τ₂)).coeff (r • a₀) := by
        have h1 : (h τ₁)⁻¹ * h τ₂ = 1 := by
          have hcent : D₁.eval τ₂ * (h τ₁)⁻¹ = (h τ₁)⁻¹ * D₁.eval τ₂ := by
            rw [h_deg τ₁, ← degElem_neg]; exact (degElem_mul_comm hB₀ hU _ _).symm
          have hcent1 : (D₁.eval τ₁)⁻¹ * (h τ₁)⁻¹ = (h τ₁)⁻¹ * (D₁.eval τ₁)⁻¹ := by
            rw [h_deg τ₁, ← degElem_neg]; exact (degElem_mul_comm hB₀ hU _ _).symm
          have hprod : (D₁.eval τ₁)⁻¹ * D₁.eval τ₂ * ((h τ₁)⁻¹ * h τ₂) =
              (D₂.eval τ₁)⁻¹ * D₂.eval τ₂ := by
            calc (D₁.eval τ₁)⁻¹ * D₁.eval τ₂ * ((h τ₁)⁻¹ * h τ₂)
                = (D₁.eval τ₁)⁻¹ * (D₁.eval τ₂ * (h τ₁)⁻¹) * h τ₂ := by group
              _ = (D₁.eval τ₁)⁻¹ * ((h τ₁)⁻¹ * D₁.eval τ₂) * h τ₂ := by rw [hcent]
              _ = ((D₁.eval τ₁)⁻¹ * (h τ₁)⁻¹) * (D₁.eval τ₂ * h τ₂) := by group
              _ = ((h τ₁)⁻¹ * (D₁.eval τ₁)⁻¹) * (D₁.eval τ₂ * h τ₂) := by rw [hcent1]
              _ = (D₂.eval τ₁)⁻¹ * D₂.eval τ₂ := by simp only [h]; group
          rw [hcross_eq] at hprod
          exact mul_left_cancel (a := (D₂.eval τ₁)⁻¹ * D₂.eval τ₂) (by simpa using hprod)
        have hlog : (logMap ((h τ₁)⁻¹ * h τ₂)).coeff (r • a₀) =
            (logMap (h τ₂)).coeff (r • a₀) - (logMap (h τ₁)).coeff (r • a₀) := by
          conv_lhs => rw [h_deg τ₁, h_deg τ₂, ← degElem_neg, ← degElem_add, logMap_degElem,
            degLie_coeff]
          simp only [hn, ↓reduceIte, Pi.add_apply, Pi.neg_apply, sub_eq_neg_add]
        rw [h1, logMap_one hB₀ hU, ScatteringLie.zero_coeff] at hlog
        linarith
      set σ₀ := posChamber (primVecs I (L + 1)) d hB₀.pos primVecs_ne_zero
      have hσ₀_sign : σ₀.sign a₀ = true := posChamber_sign hB₀.pos primVecs_ne_zero ha₀
      have hσ₀_zero : (logMap (h σ₀)).coeff (r • a₀) = 0 := by
        have hh0 : h σ₀ = 1 := by simp only [h, σ₀, D₁.eval_pos, D₂.eval_pos, inv_one, mul_one]
        rw [hh0, logMap_one hB₀ hU, ScatteringLie.zero_coeff]
      have hτ₁_zero : (logMap (h τ₁)).coeff (r • a₀) = 0 := by
        rw [hsame_half true hnn.1.2.1 hσ₀_sign, hσ₀_zero]
      cases hs : σ.sign a₀
      · rw [hsame_half false hs hnn.1.2.2.1, ← hτ_eq, hτ₁_zero]
      · rw [hsame_half true hs hσ₀_sign, hσ₀_zero]
    apply ScatteringDiagram.ext
    funext σ
    have h1 : h σ = 1 := eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU (htr_eval σ) (hcoeff_zero σ)
    exact inv_mul_eq_one.mp h1

/-! ### 4. Inductive Construction of the Consistent Cluster Scattering Diagram -/

private theorem scatteringDiagram_step_cocycle {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L)
    (n : I → ℕ) (hn : expDeg n = L + 1)
    {a₀ : I → ℕ} {r : ℕ} (hr1 : 1 ≤ r) (hn_eq : n = r • a₀)
    (s : Bool) :
    let hsub := primVecs_mono (I := I) (Nat.le_succ L)
    let Ψ : Chamber (primVecs I (L + 1)) d → ScatteringGroup B₀ d (L + 1) :=
      fun σ ↦ liftSection hB₀ hU (D.eval (restrictChamber hsub σ))
    let ω : Chamber (primVecs I (L + 1)) d → Chamber (primVecs I (L + 1)) d → ℚ :=
      fun σ₁ σ₂ ↦ -(logMap ((Ψ σ₁)⁻¹ * Ψ σ₂)).coeff n
    VertexCocycle (primVecs I (L + 1)) d {if s then toRatVec a₀ else -toRatVec a₀} ω := by
  intro hsub Ψ ω v hv σ p hwalls
  have hv_ne : weightedDotQ d (fun i ↦ (n i : ℚ)) v ≠ 0 := by
    have hvc := hv _ (Finset.mem_singleton_self _)
    have ha_ne : dotQ d a₀ v ≠ 0 := by
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left] at hvc
        change weightedDotQ d (toRatVec a₀) v ≠ 0; linarith
      · simp only [↓reduceIte] at hvc
        change weightedDotQ d (toRatVec a₀) v ≠ 0; linarith
    have hcast : (fun i ↦ (n i : ℚ)) = (r : ℚ) • toRatVec a₀ := by
      ext i; simp [hn_eq, toRatVec_apply]
    rw [hcast, weightedDotQ_smul_left]
    have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hrq ha_ne
  -- Decompose each step `(Ψ u)⁻¹ * Ψ w = k * degElem f` with `k ∈ kernelSubgroup v`
  have hstep : ∀ {a : I → ℕ} {u w : Chamber (primVecs I (L + 1)) d},
      AdjacentSymm (primVecs I (L + 1)) d a u w → dotQ d a v = 0 →
      ∃ (k : ScatteringGroup B₀ d (L + 1)) (f : (I → ℕ) → ℚ),
        k ∈ kernelSubgroup hB₀ hU v ∧
        (Ψ u)⁻¹ * Ψ w = k * degElem hB₀ hU L f ∧
        f n = -ω u w := by
    intro a u w hadj hdot
    let k : ScatteringGroup B₀ d (L + 1) :=
      liftSection hB₀ hU ((D.eval (restrictChamber hsub u))⁻¹ * D.eval (restrictChamber hsub w))
    have hk_ray : k ∈ raySubgroup hB₀ hU a := by
      refine liftSection_mem_raySubgroup hB₀ hU ?_
      by_cases haL : a ∈ primVecs I L
      · have hadjL : AdjacentSymm (primVecs I L) d a
            (restrictChamber hsub u) (restrictChamber hsub w) := by
          rcases hadj with h | h
          · exact Or.inl ((adjacent_restrictChamber hsub h).1 haL)
          · exact Or.inr ((adjacent_restrictChamber hsub h).1 haL)
        exact D.wall_mem_symm hadjL
      · have hreq : restrictChamber hsub u = restrictChamber hsub w := by
          rcases hadj with h | h
          · exact (adjacent_restrictChamber hsub h).2 haL
          · exact ((adjacent_restrictChamber hsub h).2 haL).symm
        rw [hreq, inv_mul_cancel]
        exact (raySubgroup hB₀ hU a).one_mem
    have hk_ker : k ∈ kernelSubgroup hB₀ hU v :=
      mem_kernelSubgroup_of_mem_raySubgroup hB₀ hU hdot hk_ray
    have htr1 : truncHom B₀ d L (k⁻¹ * ((Ψ u)⁻¹ * Ψ w)) = 1 := by
      simp only [map_mul, map_inv, k, Ψ, truncHom_liftSection]
      group
    set f : (I → ℕ) → ℚ := (logMap (k⁻¹ * ((Ψ u)⁻¹ * Ψ w))).coeff
    have hmul : (Ψ u)⁻¹ * Ψ w = k * degElem hB₀ hU L f := by
      have heq := eq_degElem_of_truncHom_eq_one hB₀ hU htr1
      rw [← heq, mul_inv_cancel_left]
    have hfn : f n = -ω u w := by
      have hlog : logMap ((Ψ u)⁻¹ * Ψ w) = logMap k + degLie L f := by
        rw [hmul, logMap_mul_degElem hB₀ hU]
      have hk0 : (logMap k).coeff n = 0 := by
        rw [logMap_liftSection, liftLie_coeff]
        exact (logMap ((D.eval (restrictChamber hsub u))⁻¹ *
          D.eval (restrictChamber hsub w))).zero_of_gt n (by omega)
      have hcoeff := congrArg (fun X ↦ X.coeff n) hlog
      simp only [ScatteringLie.add_coeff, hk0, zero_add, degLie_coeff, hn, ↓reduceIte] at hcoeff
      simp only [ω, neg_neg, hcoeff]
    exact ⟨k, f, hk_ker, hmul, hfn⟩
  -- Pull `degElem` out across the entire path `p`
  have hpath : ∀ {x y : Chamber (primVecs I (L + 1)) d}
      (q : ChamberPath (primVecs I (L + 1)) d {if s then toRatVec a₀ else -toRatVec a₀} x y),
      (∀ a ∈ pathWalls q, dotQ d a v = 0) →
      ∃ (K : ScatteringGroup B₀ d (L + 1)) (F : (I → ℕ) → ℚ),
        K ∈ kernelSubgroup hB₀ hU v ∧
        (Ψ x)⁻¹ * Ψ y = K * degElem hB₀ hU L F ∧
        F n = -pathSum ω q := by
    intro x y q hq
    induction q with
    | nil z _ =>
      refine ⟨1, 0, (kernelSubgroup hB₀ hU v).one_mem, ?_, ?_⟩
      · have h0 : degElem hB₀ hU L 0 = 1 := by
          have : degLie L (0 : (I → ℕ) → ℚ) = 0 := by ext m; simp
          rw [degElem_def, this, expMap_zero]
        rw [inv_mul_cancel, h0, mul_one]
      · simp [pathSum_nil]
    | cons h₁ hadj rest ih =>
      rename_i u w z a
      obtain ⟨k, f, hk, hmul1, hfn⟩ := hstep hadj (hq a (List.mem_cons_self ..))
      obtain ⟨K, F, hK, hmul2, hFn⟩ := ih fun b hb ↦ hq b (List.mem_cons_of_mem a hb)
      refine ⟨k * K, f + F, (kernelSubgroup hB₀ hU v).mul_mem hk hK, ?_, ?_⟩
      · have hprod : (Ψ u)⁻¹ * Ψ z = ((Ψ u)⁻¹ * Ψ w) * ((Ψ w)⁻¹ * Ψ z) := by group
        rw [hprod, hmul1, hmul2, degElem_add]
        have hc : degElem hB₀ hU L f * K = K * degElem hB₀ hU L f :=
          degElem_mul_comm hB₀ hU f K
        calc k * degElem hB₀ hU L f * (K * degElem hB₀ hU L F)
            = k * (degElem hB₀ hU L f * K) * degElem hB₀ hU L F := by group
          _ = k * (K * degElem hB₀ hU L f) * degElem hB₀ hU L F := by rw [hc]
          _ = k * K * (degElem hB₀ hU L f * degElem hB₀ hU L F) := by group
      · simp only [Pi.add_apply, pathSum_cons, hfn, hFn]; ring
  obtain ⟨K, F, hK, hmul, hFn⟩ := hpath p hwalls
  rw [inv_mul_cancel] at hmul
  have hKeq : K = degElem hB₀ hU L (-F) := by
    rw [degElem_neg]
    exact eq_inv_of_mul_eq_one_left hmul.symm
  have hK0 : (logMap K).coeff n = 0 := by
    by_contra hnz
    exact hv_ne (hK n hnz)
  rw [hKeq, logMap_degElem, degLie_coeff] at hK0
  simp only [hn, ↓reduceIte, Pi.neg_apply, hFn, neg_neg] at hK0
  exact hK0

/-- Existence of a consistent cluster scattering diagram at every degree `L`. -/
theorem ScatteringDiagram.exists {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) :
    ∀ L : ℕ, Nonempty (ScatteringDiagram hB₀ hU L)
  | 0 => ⟨{
      eval := fun _ ↦ 1
      eval_pos := rfl
      wall_mem := fun _ ↦ by simp
      incoming_init := fun {k _ _} hnn ↦ by
        have h := hnn.1.1
        have hdeg : expDeg (Pi.single k 1 : I → ℕ) = 1 := by simp [expDeg_def]
        have hle := (mem_primVecs.mp h).1
        omega
      incoming_other := fun _ hnn ↦ by
        have h := (mem_primVecs.mp hnn.1.1)
        have h0 : expDeg _ = 0 := Nat.eq_zero_of_le_zero h.1
        exact absurd (expDeg_eq_zero_iff.mp h0) h.2.1
    }⟩
  | L + 1 => by
    classical
    obtain ⟨D⟩ := ScatteringDiagram.exists hB₀ hU L
    set hsub := primVecs_mono (I := I) (Nat.le_succ L)
    let Ψ : Chamber (primVecs I (L + 1)) d → ScatteringGroup B₀ d (L + 1) :=
      fun σ ↦ liftSection hB₀ hU (D.eval (restrictChamber hsub σ))
    set σ₀ := posChamber (primVecs I (L + 1)) d hB₀.pos primVecs_ne_zero
    have hΨ_pos : Ψ σ₀ = 1 := by
      simp only [Ψ, σ₀, restrictChamber_posChamber, D.eval_pos, liftSection_one]
    -- For each `n` with `expDeg n = L + 1`, construct its glued coboundary potential `φ n`
    have hpot : ∀ n : I → ℕ, expDeg n = L + 1 →
        ∃ (a₀ : I → ℕ) (r : ℕ), a₀ ∈ primVecs I (L + 1) ∧ 1 ≤ r ∧ n = r • a₀ ∧
          ∃ φ : Chamber (primVecs I (L + 1)) d → ℚ,
            φ σ₀ = 0 ∧
            (∀ {b : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
              Adjacent (primVecs I (L + 1)) d b σ₁ σ₂ → b ≠ a₀ →
              (logMap ((Ψ σ₁)⁻¹ * Ψ σ₂)).coeff n + (φ σ₂ - φ σ₁) = 0) ∧
            (∃ τ₁ τ₂ : Chamber (primVecs I (L + 1)) d,
              NearNeg (primVecs I (L + 1)) d B₀ a₀ τ₁ τ₂ ∧
              (logMap ((Ψ τ₁)⁻¹ * Ψ τ₂)).coeff n + (φ τ₂ - φ τ₁) =
                if hk : ∃ k : I, a₀ = Pi.single k 1 then
                  (initWallLie d (L + 1) (Classical.choose hk)).coeff n
                else 0) := by
      intro n hn
      have hn0 : n ≠ 0 := by intro h0; rw [h0, expDeg_zero] at hn; omega
      obtain ⟨a₀, r, ha₀_prim, hr1, hn_eq, hdeg_a₀⟩ := exists_primVec_of_ne_zero hn0
      have ha₀ : a₀ ∈ primVecs I (L + 1) := mem_primVecs.mpr ⟨by omega, ha₀_prim⟩
      let ω : Chamber (primVecs I (L + 1)) d → Chamber (primVecs I (L + 1)) d → ℚ :=
        fun σ₁ σ₂ ↦ -(logMap ((Ψ σ₁)⁻¹ * Ψ σ₂)).coeff n
      have hsym : ∀ σ₁ σ₂, ω σ₁ σ₂ = -ω σ₂ σ₁ := fun σ₁ σ₂ ↦ by
        have hinv : (Ψ σ₂)⁻¹ * Ψ σ₁ = ((Ψ σ₁)⁻¹ * Ψ σ₂)⁻¹ := by group
        simp only [ω, hinv, logMap_inv hB₀ hU, ScatteringLie.neg_coeff, neg_neg]
      have hvc_pos : VertexCocycle (primVecs I (L + 1)) d {toRatVec a₀} ω := by
        simpa using scatteringDiagram_step_cocycle D n hn hr1 hn_eq true
      have hvc_neg : VertexCocycle (primVecs I (L + 1)) d {-toRatVec a₀} ω := by
        simpa using scatteringDiagram_step_cocycle D n hn hr1 hn_eq false
      obtain ⟨φPos, hφPos⟩ := exists_coboundary_on_cone hB₀.pos primVecs_isPrimVec hsym hvc_pos
      obtain ⟨φNeg, hφNeg⟩ := exists_coboundary_on_cone hB₀.pos primVecs_isPrimVec hsym hvc_neg
      obtain ⟨τ₁, τ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec ha₀
      let target : ℚ :=
        if hk : ∃ k : I, a₀ = Pi.single k 1 then
          (initWallLie d (L + 1) (Classical.choose hk)).coeff n
        else 0
      let shift : ℚ := target - (logMap ((Ψ τ₁)⁻¹ * Ψ τ₂)).coeff n - (φNeg τ₂ - φPos τ₁)
      let φ₀ : Chamber (primVecs I (L + 1)) d → ℚ :=
        fun σ ↦ if σ.sign a₀ then φPos σ else φNeg σ + shift
      let φ : Chamber (primVecs I (L + 1)) d → ℚ := fun σ ↦ φ₀ σ - φ₀ σ₀
      refine ⟨a₀, r, ha₀, hr1, hn_eq, φ, sub_self _, ?_, τ₁, τ₂, hnn, ?_⟩
      · intro b σ₁ σ₂ hadj hne
        have hsame : σ₁.sign a₀ = σ₂.sign a₀ := hadj.2.2.2 a₀ ha₀ hne.symm
        have hdiff : φ σ₂ - φ σ₁ = φ₀ σ₂ - φ₀ σ₁ := by simp only [φ]; ring
        rw [hdiff]
        cases hs : σ₁.sign a₀
        · have hs2 : σ₂.sign a₀ = false := hsame.symm.trans hs
          have h1 := (chamber_inCone_single_sign ha₀ σ₁).2 hs
          have h2 := (chamber_inCone_single_sign ha₀ σ₂).2 hs2
          have hcb := hφNeg σ₁ σ₂ h1 h2 ⟨b, Or.inl hadj⟩
          simp only [φ₀, hs, hs2, Bool.false_eq_true, ↓reduceIte, ω] at hcb ⊢
          linarith
        · have hs2 : σ₂.sign a₀ = true := hsame.symm.trans hs
          have h1 := (chamber_inCone_single_sign ha₀ σ₁).1 hs
          have h2 := (chamber_inCone_single_sign ha₀ σ₂).1 hs2
          have hcb := hφPos σ₁ σ₂ h1 h2 ⟨b, Or.inl hadj⟩
          simp only [φ₀, hs, hs2, ↓reduceIte, ω] at hcb ⊢
          linarith
      · have hdiff : φ τ₂ - φ τ₁ = φ₀ τ₂ - φ₀ τ₁ := by simp only [φ]; ring
        rw [hdiff]
        simp only [φ₀, hnn.1.2.1, hnn.1.2.2.1, ↓reduceIte, Bool.false_eq_true, shift, target]
        ring
    -- Assemble `φFun σ n` across all `n` of degree `L + 1`
    let φFun : Chamber (primVecs I (L + 1)) d → (I → ℕ) → ℚ :=
      fun σ n ↦
        if hn : expDeg n = L + 1 then
          Classical.choose (Classical.choose_spec (Classical.choose_spec (hpot n hn))).2.2.2 σ
        else 0
    let ev : Chamber (primVecs I (L + 1)) d → ScatteringGroup B₀ d (L + 1) :=
      fun σ ↦ Ψ σ * degElem hB₀ hU L (φFun σ)
    have hev_cross : ∀ σ₁ σ₂ : Chamber (primVecs I (L + 1)) d,
        (ev σ₁)⁻¹ * ev σ₂ =
          ((Ψ σ₁)⁻¹ * Ψ σ₂) * degElem hB₀ hU L (φFun σ₂ - φFun σ₁) := fun σ₁ σ₂ ↦ by
      simp only [ev, mul_inv_rev, sub_eq_add_neg, degElem_add, degElem_neg]
      have hc : (degElem hB₀ hU L (φFun σ₁))⁻¹ * (Ψ σ₁)⁻¹ =
          (Ψ σ₁)⁻¹ * (degElem hB₀ hU L (φFun σ₁))⁻¹ := by
        rw [← degElem_neg]; exact degElem_mul_comm hB₀ hU _ _
      have hc2 : (degElem hB₀ hU L (φFun σ₁))⁻¹ * Ψ σ₂ =
          Ψ σ₂ * (degElem hB₀ hU L (φFun σ₁))⁻¹ := by
        rw [← degElem_neg]; exact degElem_mul_comm hB₀ hU _ _
      calc (degElem hB₀ hU L (φFun σ₁))⁻¹ * (Ψ σ₁)⁻¹ * (Ψ σ₂ * degElem hB₀ hU L (φFun σ₂))
          = (Ψ σ₁)⁻¹ * ((degElem hB₀ hU L (φFun σ₁))⁻¹ * Ψ σ₂) * degElem hB₀ hU L (φFun σ₂) := by
            rw [hc]; group
        _ = (Ψ σ₁)⁻¹ * (Ψ σ₂ * (degElem hB₀ hU L (φFun σ₁))⁻¹) * degElem hB₀ hU L (φFun σ₂) := by
            rw [hc2]
        _ = (Ψ σ₁)⁻¹ * Ψ σ₂ * (degElem hB₀ hU L (φFun σ₂) * (degElem hB₀ hU L (φFun σ₁))⁻¹) := by
            have hc3 : (degElem hB₀ hU L (φFun σ₁))⁻¹ * degElem hB₀ hU L (φFun σ₂) =
                degElem hB₀ hU L (φFun σ₂) * (degElem hB₀ hU L (φFun σ₁))⁻¹ := by
              rw [← degElem_neg]; exact degElem_mul_comm hB₀ hU _ _
            rw [← hc3]; group
    have hev_log_deg : ∀ (σ₁ σ₂ : Chamber (primVecs I (L + 1)) d) (n : I → ℕ),
        expDeg n = L + 1 →
        (logMap ((ev σ₁)⁻¹ * ev σ₂)).coeff n =
          (logMap ((Ψ σ₁)⁻¹ * Ψ σ₂)).coeff n + (φFun σ₂ n - φFun σ₁ n) := fun σ₁ σ₂ n hn ↦ by
      rw [hev_cross, logMap_mul_degElem hB₀ hU, ScatteringLie.add_coeff, degLie_coeff]
      simp only [hn, ↓reduceIte, Pi.sub_apply]
    have hev_trunc : ∀ σ₁ σ₂ : Chamber (primVecs I (L + 1)) d,
        truncHom B₀ d L ((ev σ₁)⁻¹ * ev σ₂) =
          (D.eval (restrictChamber hsub σ₁))⁻¹ * D.eval (restrictChamber hsub σ₂) := fun σ₁ σ₂ ↦ by
      rw [hev_cross, map_mul, truncHom_degElem, mul_one, map_mul, map_inv]
      simp only [Ψ, truncHom_liftSection]
    have hwall : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d},
        Adjacent (primVecs I (L + 1)) d a σ₁ σ₂ →
        (ev σ₁)⁻¹ * ev σ₂ ∈ raySubgroup hB₀ hU a := by
      intro a σ₁ σ₂ hadj n hne
      by_cases hle : expDeg n ≤ L
      · have htr_ne : (logMap (truncHom B₀ d L ((ev σ₁)⁻¹ * ev σ₂))).coeff n ≠ 0 := by
          rw [logMap_truncHom hB₀ hU, truncLie_coeff]
          simp only [hle, ↓reduceIte]
          exact hne
        rw [hev_trunc] at htr_ne
        by_cases haL : a ∈ primVecs I L
        · exact D.wall_mem ((adjacent_restrictChamber hsub hadj).1 haL) n htr_ne
        · rw [(adjacent_restrictChamber hsub hadj).2 haL, inv_mul_cancel,
            logMap_one hB₀ hU, ScatteringLie.zero_coeff] at htr_ne
          exact absurd rfl htr_ne
      · by_cases heq : expDeg n = L + 1
        · set a₀ := Classical.choose (hpot n heq)
          set r := Classical.choose (Classical.choose_spec (hpot n heq))
          have hspec := Classical.choose_spec (Classical.choose_spec (hpot n heq))
          have hφspec := Classical.choose_spec hspec.2.2.2
          by_cases ha : a = a₀
          · subst ha; exact ⟨r, hspec.2.2.1⟩
          · exfalso; apply hne
            rw [hev_log_deg σ₁ σ₂ n heq]
            simp only [φFun, heq, ↓reduceDIte]
            exact hφspec.2.1 hadj ha
        · have hgt : L + 1 < expDeg n := by omega
          exact absurd ((logMap ((ev σ₁)⁻¹ * ev σ₂)).zero_of_gt n hgt) hne
    have hpos : ev σ₀ = 1 := by
      have h0 : degLie L (φFun σ₀) = 0 := by
        ext n
        rw [degLie_coeff, ScatteringLie.zero_coeff]
        split_ifs with hn
        · simp only [φFun, hn, ↓reduceDIte]
          exact (Classical.choose_spec
            (Classical.choose_spec (Classical.choose_spec (hpot n hn))).2.2.2).1
        · rfl
      simp only [ev, hΨ_pos, one_mul, degElem_def, h0, expMap_zero]
    -- Helper: verify incoming value at any `NearNeg` pair using `nearNeg_crossing_eq`
    have hin_deg : ∀ {a : I → ℕ} {σ₁ σ₂ : Chamber (primVecs I (L + 1)) d}
        (hnn : NearNeg (primVecs I (L + 1)) d B₀ a σ₁ σ₂)
        {n : I → ℕ} (hn : expDeg n = L + 1),
        (logMap ((ev σ₁)⁻¹ * ev σ₂)).coeff n =
          if hk : ∃ k : I, a = Pi.single k 1 then
            (initWallLie d (L + 1) (Classical.choose hk)).coeff n
          else 0 := by
      intro a σ₁ σ₂ hnn n hn
      set a₀ := Classical.choose (hpot n hn)
      set r := Classical.choose (Classical.choose_spec (hpot n hn))
      have hspec := Classical.choose_spec (Classical.choose_spec (hpot n hn))
      have hφspec := Classical.choose_spec hspec.2.2.2
      by_cases ha : a = a₀
      · subst ha
        obtain ⟨τ₁, τ₂, hnnτ, hval⟩ := hφspec.2.2
        rw [nearNeg_crossing_eq hB₀ hU ev hwall hnn hnnτ, hev_log_deg τ₁ τ₂ n hn]
        simp only [φFun, hn, ↓reduceDIte]
        exact hval
      · have hlhs : (logMap ((ev σ₁)⁻¹ * ev σ₂)).coeff n = 0 := by
          by_contra hnz
          obtain ⟨r', hr'⟩ := hwall hnn.1 n hnz
          have hr'1 : 1 ≤ r' := by
            by_contra hlt
            have hr'0 : r' = 0 := by omega
            rw [hr'0, zero_smul] at hr'
            have h0 : expDeg n = 0 := by rw [hr', expDeg_zero]
            omega
          exact ha (primVec_unique (primVecs_isPrimVec a hnn.1.1)
            (primVecs_isPrimVec a₀ hspec.1) hr'1 (hr'.symm.trans hspec.2.2.1)).1
        rw [hlhs]
        split_ifs with hk
        · symm
          by_contra hnz
          have hmem := initWallElem_mem_raySubgroup hB₀ hU (L + 1) (Classical.choose hk) n
          rw [logMap_initWallElem] at hmem
          obtain ⟨r', hr'⟩ := hmem hnz
          rw [← Classical.choose_spec hk] at hr'
          have hr'1 : 1 ≤ r' := by
            by_contra hlt
            have hr'0 : r' = 0 := by omega
            rw [hr'0, zero_smul] at hr'
            have h0 : expDeg n = 0 := by rw [hr', expDeg_zero]
            omega
          exact ha (primVec_unique (primVecs_isPrimVec a hnn.1.1)
            (primVecs_isPrimVec a₀ hspec.1) hr'1 (hr'.symm.trans hspec.2.2.1)).1
        · rfl
    refine ⟨⟨ev, hpos, hwall, ?_, ?_⟩⟩
    · intro k σ₁ σ₂ hnn
      have htr : truncHom B₀ d L (((ev σ₁)⁻¹ * ev σ₂) * (initWallElem hB₀ hU (L + 1) k)⁻¹) = 1 := by
        rw [map_mul, map_inv, hev_trunc, truncHom_initWallElem]
        by_cases hL0 : L = 0
        · subst hL0
          rw [eq_one_of_deg_zero ((D.eval _)⁻¹ * D.eval _),
            eq_one_of_deg_zero (initWallElem hB₀ hU 0 k)]
          simp
        · have hkL : (Pi.single k 1 : I → ℕ) ∈ primVecs I L :=
            single_mem_primVecs (Nat.pos_of_ne_zero hL0) k
          rw [D.incoming_init (nearNeg_restrictChamber hsub hkL hnn), mul_inv_cancel]
      have hdeg0 : ∀ n, expDeg n = L + 1 →
          (logMap (((ev σ₁)⁻¹ * ev σ₂) * (initWallElem hB₀ hU (L + 1) k)⁻¹)).coeff n = 0 := by
        intro n hn
        have hray1 : (ev σ₁)⁻¹ * ev σ₂ ∈ raySubgroup hB₀ hU (Pi.single k 1) := hwall hnn.1
        have hray2 : (initWallElem hB₀ hU (L + 1) k)⁻¹ ∈ raySubgroup hB₀ hU (Pi.single k 1) :=
          (raySubgroup hB₀ hU _).inv_mem (initWallElem_mem_raySubgroup hB₀ hU (L + 1) k)
        rw [raySubgroup_mul_logMap hB₀ hU (Pi.single k 1) hray1 hray2, ScatteringLie.add_coeff,
          logMap_inv hB₀ hU, ScatteringLie.neg_coeff, hin_deg hnn hn]
        have hex : ∃ k' : I, (Pi.single k 1 : I → ℕ) = Pi.single k' 1 := ⟨k, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hk_eq : Classical.choose hex = k := by
          have h := congr_fun (Classical.choose_spec hex) (Classical.choose hex)
          by_contra hne
          simp [hne] at h
        rw [hk_eq, logMap_initWallElem, add_neg_cancel]
      exact mul_inv_eq_one.mp (eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU htr hdeg0)
    · intro a σ₁ σ₂ hnotk hnn
      have htr : truncHom B₀ d L ((ev σ₁)⁻¹ * ev σ₂) = 1 := by
        rw [hev_trunc]
        by_cases haL : a ∈ primVecs I L
        · exact D.incoming_other hnotk (nearNeg_restrictChamber hsub haL hnn)
        · rw [(adjacent_restrictChamber hsub hnn.1).2 haL, inv_mul_cancel]
      refine eq_one_of_truncHom_eq_one_of_deg_zero hB₀ hU htr fun n hn ↦ ?_
      rw [hin_deg hnn hn]
      have hnex : ¬ ∃ k : I, a = Pi.single k 1 := by push Not; exact hnotk
      simp [hnex]

/-! ### 5. The Canonical Consistent Cluster Scattering Diagram -/

/-- The unique canonical formal cluster scattering diagram of degree `L` for `(B₀, d)`. -/
noncomputable def canonicalDiagram {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) :
    ScatteringDiagram hB₀ hU L :=
  Classical.choice (ScatteringDiagram.exists hB₀ hU L)

/-- Every consistent degree-`L` cluster scattering diagram equals `canonicalDiagram hB₀ hU L`. -/
theorem eq_canonicalDiagram {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) :
    D = canonicalDiagram hB₀ hU L :=
  ScatteringDiagram.unique D (canonicalDiagram hB₀ hU L)

/-- Truncating `canonicalDiagram hB₀ hU (L + 1)` via `truncHom B₀ d L` recovers
`canonicalDiagram hB₀ hU L` on the restricted chamber. -/
theorem truncHom_canonicalDiagram {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ)
    (σ : Chamber (primVecs I (L + 1)) d) :
    truncHom B₀ d L ((canonicalDiagram hB₀ hU (L + 1)).eval σ) =
      (canonicalDiagram hB₀ hU L).eval
        (restrictChamber (primVecs_mono (Nat.le_succ L)) σ) := by
  rw [(canonicalDiagram hB₀ hU (L + 1)).truncHom_eval σ,
    eq_canonicalDiagram (canonicalDiagram hB₀ hU (L + 1)).trunc]

/-! ### 6. Non-Vacuity and Nontriviality Witnesses -/

/-- Nontriviality witness: when `I` is nonempty and `1 ≤ L`, every `ScatteringDiagram hB₀ hU L`
takes at least two distinct values across chambers. -/
theorem ScatteringDiagram.exists_eval_ne {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) :
    ∃ σ₁ σ₂ : Chamber (primVecs I L) d, D.eval σ₁ ≠ D.eval σ₂ := by
  obtain ⟨k⟩ := ‹Nonempty I›
  have hk : (Pi.single k 1 : I → ℕ) ∈ primVecs I L := single_mem_primVecs hL k
  obtain ⟨σ₁, σ₂, hnn⟩ := exists_nearNeg hB₀ primVecs_isPrimVec hk
  refine ⟨σ₁, σ₂, fun heq ↦ ?_⟩
  have hcross := D.incoming_init hnn
  rw [heq, inv_mul_cancel] at hcross
  exact initWallElem_ne_one hB₀ hU hL k hcross.symm

/-- Non-constancy witness: when `I` is nonempty and `1 ≤ L`, no `ScatteringDiagram hB₀ hU L` is
constantly `1`. -/
theorem ScatteringDiagram.exists_eval_ne_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ}
    {hB₀ : B₀.IsSkewSymmetrizer d} {hU : IsUnit B₀.det}
    (D : ScatteringDiagram hB₀ hU L) (hL : 1 ≤ L) :
    ∃ σ : Chamber (primVecs I L) d, D.eval σ ≠ 1 := by
  obtain ⟨σ₁, σ₂, hne⟩ := D.exists_eval_ne hL
  by_cases h1 : D.eval σ₁ = 1
  · exact ⟨σ₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
  · exact ⟨σ₁, h1⟩

/-- Concrete rank-2 witness: on the unimodular skew-symmetric type-$A_2$ exchange matrix on `Fin 2`,
the canonical degree-1 scattering diagram takes a non-identity value on some chamber (and equals
`1` on `posChamber`). -/
theorem exists_nontrivial_canonicalDiagram_fin_two :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ)
      (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det),
      ∃ σ : Chamber (primVecs (Fin 2) 1) d,
        (canonicalDiagram hB₀ hU 1).eval σ ≠ 1 ∧
        (canonicalDiagram hB₀ hU 1).eval
          (posChamber (primVecs (Fin 2) 1) d hB₀.pos primVecs_ne_zero) = 1 := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let d : Fin 2 → ℤ := fun _ ↦ 1
  have hB₀ : B₀.IsSkewSymmetrizer d :=
    ⟨fun _ ↦ zero_lt_one, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀, d]⟩
  have hU : IsUnit B₀.det := by rw [Matrix.det_fin_two]; simp [B₀]
  obtain ⟨σ, hne⟩ := (canonicalDiagram hB₀ hU 1).exists_eval_ne_one le_rfl
  exact ⟨B₀, d, hB₀, hU, σ, hne, (canonicalDiagram hB₀ hU 1).eval_posChamber⟩

end ScatteringDiagramSection

end TauCeti
