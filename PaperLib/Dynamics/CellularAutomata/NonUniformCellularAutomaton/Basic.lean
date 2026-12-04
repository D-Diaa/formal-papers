module

public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Constructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Basic

/-!
# Non-Uniform Cellular Automata on `ℤ^d`

This module develops the foundational combinatorial and topological theory of $d$-dimensional
non-uniform cellular automata (NUCA) on integer lattices $\mathbb{Z}^d = \mathrm{Fin}\, d \to
\mathbb{Z}$ over a state alphabet $S$.

## Main declarations

- **Patterns, domain translations, and lattice shifts**: `PaperLib.Dynamics.restrictPattern`,
  `PaperLib.Dynamics.translateDomain`, `PaperLib.Dynamics.IsTranslatedCopy`,
  `PaperLib.Dynamics.latticeShift`, and `PaperLib.Dynamics.latticeShiftHomeomorph`, together with
  `_def`, `_apply`, `_iff`, cardinality, nonemptiness, translation-invariance
  (`PaperLib.Dynamics.translateDomain_eq_self_iff`), and continuity APIs.
- **Hypercubes and radius balls in $\mathbb{Z}^d$**: `PaperLib.Dynamics.hypercube`,
  `PaperLib.Dynamics.hypercubeSubcube`, `PaperLib.Dynamics.innerHypercube`, and
  `PaperLib.Dynamics.radiusBall`, together with exact cardinality
  (`PaperLib.Dynamics.card_hypercube`, `PaperLib.Dynamics.card_innerHypercube`), tiling
  (`PaperLib.Dynamics.hypercube_mul_eq_biUnion_subcube`,
  `PaperLib.Dynamics.pairwiseDisjoint_hypercubeSubcube`), and interior-neighborhood containment
  (`PaperLib.Dynamics.add_mem_hypercube_of_mem_innerHypercube`).
- **Recurrence and uniform recurrence**: `PaperLib.Dynamics.IsRecurrentConf` and
  `PaperLib.Dynamics.IsUniformlyRecurrentConf`, including
  `PaperLib.Dynamics.isRecurrentConf_iff`,
  `PaperLib.Dynamics.IsRecurrentConf.infinite_occurrences`,
  `PaperLib.Dynamics.IsRecurrentConf.exists_pairwiseDisjoint_copies`,
  `PaperLib.Dynamics.IsUniformlyRecurrentConf.isRecurrentConf`, and functoriality under symbol
  maps.
- **Asymptotic configurations, pre-injectivity, and surjunctivity**:
  `PaperLib.Dynamics.diffSet`, `PaperLib.Dynamics.AreAsymptotic`,
  `PaperLib.Dynamics.stateSupport`, `PaperLib.Dynamics.IsPreInjective`, and
  `PaperLib.Dynamics.IsSurjunctiveMap`.
- **Non-uniform cellular automata**: `PaperLib.Dynamics.NonUniformCA`,
  `PaperLib.Dynamics.nbhdCell`, `PaperLib.Dynamics.nbhdDomain`,
  `PaperLib.Dynamics.NonUniformCA.ofTemplate`, `PaperLib.Dynamics.NonUniformCA.globalRule`,
  `PaperLib.Dynamics.NonUniformCA.partialRule`, and `PaperLib.Dynamics.NonUniformCA.HasRadius`,
  together with translation covariance
  (`PaperLib.Dynamics.NonUniformCA.globalRule_latticeShift_apply`,
  `PaperLib.Dynamics.NonUniformCA.surjective_partialRule_translateDomain_iff`), continuity
  (`PaperLib.Dynamics.NonUniformCA.continuous_globalRule_of_continuous`,
  `PaperLib.Dynamics.NonUniformCA.continuous_globalRule`), and the local-to-global surjectivity
  characterizations
  `PaperLib.Dynamics.NonUniformCA.surjective_globalRule_iff_forall_surjective_partialRule` and
  `PaperLib.Dynamics.NonUniformCA.surjective_globalRule_iff_forall_hypercube_surjective_partialRule`
  (over arbitrary finite domains and positive-width hypercubes).
- **Concrete non-vacuity and separation witnesses on `Bool`**: an alternating periodic
  uniformly recurrent $1$-dimensional NUCA (`PaperLib.Dynamics.alternatingFlipNUCA`) that is both
  surjective and pre-injective, and two non-recurrent $1$-dimensional NUCAs
  (`PaperLib.Dynamics.splitOutwardNUCA` and `PaperLib.Dynamics.splitInwardNUCA`) separating
  surjectivity from pre-injectivity in both directions.
-/

public section

namespace PaperLib.Dynamics

/-! ### Pattern restriction, domain translation, translated copies, and lattice shifts -/

section PatternsAndShifts

variable {d : ℕ} {S : Type*}

/-- Restriction of a configuration `c : (Fin d → ℤ) → S` to a finite domain
`D : Finset (Fin d → ℤ)`, returning the finite pattern `D → S`. -/
def restrictPattern (c : (Fin d → ℤ) → S) (D : Finset (Fin d → ℤ)) : D → S :=
  fun x ↦ c x.1

/-- Definitional expansion of `restrictPattern`. -/
theorem restrictPattern_def (c : (Fin d → ℤ) → S) (D : Finset (Fin d → ℤ)) :
    restrictPattern c D = fun x ↦ c x.1 := by rfl

@[simp, grind =]
theorem restrictPattern_apply (c : (Fin d → ℤ) → S) (D : Finset (Fin d → ℤ)) (x : D) :
    restrictPattern c D x = c x.1 := by rfl

/-- Translation of a finite domain `D ⊆ ℤ^d` by a lattice vector `r ∈ ℤ^d`:
`{x + r | x ∈ D}`. -/
def translateDomain (r : Fin d → ℤ) (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  D.map (Equiv.addRight r).toEmbedding

/-- Definitional expansion of `translateDomain`. -/
theorem translateDomain_def (r : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    translateDomain r D = D.map (Equiv.addRight r).toEmbedding := by rfl

@[simp, grind =]
theorem mem_translateDomain_iff {r x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} :
    x ∈ translateDomain r D ↔ x - r ∈ D := by
  simp only [translateDomain, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [add_sub_cancel_right] using hy,
    fun hx ↦ ⟨x - r, hx, sub_add_cancel x r⟩⟩

@[grind =]
theorem add_mem_translateDomain_iff {r x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} :
    x + r ∈ translateDomain r D ↔ x ∈ D := by
  simp only [mem_translateDomain_iff, add_sub_cancel_right]

@[simp, grind =]
theorem card_translateDomain (r : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    (translateDomain r D).card = D.card := Finset.card_map _

@[simp, grind =]
theorem translateDomain_zero (D : Finset (Fin d → ℤ)) :
    translateDomain (0 : Fin d → ℤ) D = D := by ext x; simp

@[simp, grind =]
theorem translateDomain_add (r s : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    translateDomain (r + s) D = translateDomain s (translateDomain r D) := by
  ext x; simp only [mem_translateDomain_iff, sub_add_eq_sub_sub_swap]

@[simp, grind =]
theorem translateDomain_empty (r : Fin d → ℤ) :
    translateDomain r (∅ : Finset (Fin d → ℤ)) = ∅ := by ext x; simp

@[simp, grind =]
theorem translateDomain_nonempty {r : Fin d → ℤ} {D : Finset (Fin d → ℤ)} :
    (translateDomain r D).Nonempty ↔ D.Nonempty := Finset.map_nonempty

@[simp, grind =]
theorem translateDomain_subset_iff {r : Fin d → ℤ} {D E : Finset (Fin d → ℤ)} :
    translateDomain r D ⊆ translateDomain r E ↔ D ⊆ E :=
  ⟨fun h _ hx ↦ add_mem_translateDomain_iff.mp (h (add_mem_translateDomain_iff.mpr hx)),
   fun h _ hx ↦ mem_translateDomain_iff.mpr (h (mem_translateDomain_iff.mp hx))⟩

private lemma not_closed_add_nonzero {F : Finset (Fin d → ℤ)} (hF : F.Nonempty)
    {s : Fin d → ℤ} (hs : s ≠ 0) (hstep : ∀ x ∈ F, x + s ∈ F) : False := by
  have hex : ∃ i : Fin d, s i ≠ 0 := by
    by_contra h; push Not at h; exact hs (funext h)
  obtain ⟨i, hi⟩ := hex
  let S : Finset ℤ := F.image (fun x ↦ x i)
  have hS : S.Nonempty := hF.image _
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · obtain ⟨x, hxF, hxmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    have hle : S.min' hS ≤ (x + s) i :=
      Finset.min'_le S _ (Finset.mem_image.mpr ⟨x + s, hstep x hxF, rfl⟩)
    simp only [Pi.add_apply] at hle; omega
  · obtain ⟨x, hxF, hxmax⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    have hle : (x + s) i ≤ S.max' hS :=
      Finset.le_max' S _ (Finset.mem_image.mpr ⟨x + s, hstep x hxF, rfl⟩)
    simp only [Pi.add_apply] at hle; omega

/-- A finite nonempty domain `D ⊆ ℤ^d` is invariant under translation by `r` if and only if
`r = 0`. -/
theorem translateDomain_eq_self_iff {r : Fin d → ℤ} {D : Finset (Fin d → ℤ)} (hD : D.Nonempty) :
    translateDomain r D = D ↔ r = 0 := by
  refine ⟨fun hEq ↦ ?_, fun hr ↦ hr ▸ translateDomain_zero D⟩
  by_contra hr
  exact not_closed_add_nonzero hD hr fun x hx ↦ hEq ▸ add_mem_translateDomain_iff.mpr hx

/-- A finite pattern `p₂ : E → S` is a translated copy of `p₁ : D → S` if `E = translateDomain r D`
for some `r ∈ ℤ^d` and `p₁ x = p₂ (x + r)` for all `x ∈ D`. -/
def IsTranslatedCopy {D E : Finset (Fin d → ℤ)} (p₁ : D → S) (p₂ : E → S) : Prop :=
  ∃ r : Fin d → ℤ, ∃ hE : E = translateDomain r D,
    ∀ (x : Fin d → ℤ) (hx : x ∈ D),
      p₁ ⟨x, hx⟩ = p₂ ⟨x + r, hE ▸ add_mem_translateDomain_iff.mpr hx⟩

/-- Definitional expansion of `IsTranslatedCopy`. -/
theorem isTranslatedCopy_def {D E : Finset (Fin d → ℤ)} (p₁ : D → S) (p₂ : E → S) :
    IsTranslatedCopy p₁ p₂ ↔
      ∃ r : Fin d → ℤ, ∃ hE : E = translateDomain r D,
        ∀ (x : Fin d → ℤ) (hx : x ∈ D),
          p₁ ⟨x, hx⟩ = p₂ ⟨x + r, hE ▸ add_mem_translateDomain_iff.mpr hx⟩ := Iff.rfl

/-- Characterization of translated copies between two restrictions of the same configuration. -/
@[grind =]
theorem isTranslatedCopy_restrictPattern_iff (c : (Fin d → ℤ) → S)
    (D E : Finset (Fin d → ℤ)) :
    IsTranslatedCopy (restrictPattern c D) (restrictPattern c E) ↔
      ∃ r : Fin d → ℤ, E = translateDomain r D ∧ ∀ x ∈ D, c x = c (x + r) :=
  ⟨fun ⟨r, hE, h⟩ ↦ ⟨r, hE, h⟩, fun ⟨r, hE, h⟩ ↦ ⟨r, hE, h⟩⟩

/-- Lattice translation (right shift by `r ∈ ℤ^d`) on configurations `(Fin d → ℤ) → S`:
`(latticeShift r c) x = c (x - r)`. -/
def latticeShift (r : Fin d → ℤ) (c : (Fin d → ℤ) → S) : (Fin d → ℤ) → S :=
  fun x ↦ c (x - r)

/-- Definitional expansion of `latticeShift`. -/
theorem latticeShift_def (r : Fin d → ℤ) (c : (Fin d → ℤ) → S) :
    latticeShift r c = fun x ↦ c (x - r) := by rfl

@[simp, grind =]
theorem latticeShift_apply (r : Fin d → ℤ) (c : (Fin d → ℤ) → S) (x : Fin d → ℤ) :
    latticeShift r c x = c (x - r) := by rfl

@[simp, grind =]
theorem latticeShift_zero (c : (Fin d → ℤ) → S) :
    latticeShift (0 : Fin d → ℤ) c = c := by funext x; simp

theorem latticeShift_add (r s : Fin d → ℤ) (c : (Fin d → ℤ) → S) :
    latticeShift (r + s) c = latticeShift s (latticeShift r c) := by
  funext x; simp only [latticeShift_apply, sub_add_eq_sub_sub_swap]

@[simp, grind =]
theorem latticeShift_latticeShift (r s : Fin d → ℤ) (c : (Fin d → ℤ) → S) :
    latticeShift s (latticeShift r c) = latticeShift (r + s) c :=
  (latticeShift_add r s c).symm

/-- Lattice translation `latticeShift r` is continuous in the product topology on
`(Fin d → ℤ) → S`. -/
@[fun_prop]
theorem continuous_latticeShift [TopologicalSpace S] (r : Fin d → ℤ) :
    Continuous (latticeShift (S := S) r) :=
  continuous_pi fun x ↦ continuous_apply (x - r)

/-- Homeomorphism of `(Fin d → ℤ) → S` induced by lattice translation `latticeShift r`,
with inverse `latticeShift (-r)`. -/
def latticeShiftHomeomorph [TopologicalSpace S] (r : Fin d → ℤ) :
    ((Fin d → ℤ) → S) ≃ₜ ((Fin d → ℤ) → S) where
  toFun := latticeShift r
  invFun := latticeShift (-r)
  left_inv c := by funext x; simp
  right_inv c := by funext x; simp
  continuous_toFun := continuous_latticeShift r
  continuous_invFun := continuous_latticeShift (-r)

@[simp, grind =]
theorem latticeShiftHomeomorph_apply [TopologicalSpace S] (r : Fin d → ℤ)
    (c : (Fin d → ℤ) → S) :
    latticeShiftHomeomorph r c = latticeShift r c := by rfl

@[simp, grind =]
theorem latticeShiftHomeomorph_symm_apply [TopologicalSpace S] (r : Fin d → ℤ)
    (c : (Fin d → ℤ) → S) :
    (latticeShiftHomeomorph r).symm c = latticeShift (-r) c := by rfl

end PatternsAndShifts

/-! ### Hypercubes and radius balls in `ℤ^d` -/

section HypercubesAndBalls

variable {d : ℕ}

/-- The `w`-wide discrete hypercube in `ℤ^d` anchored at `origin`:
`{x ∈ ℤ^d | ∀ i, origin i ≤ x i ∧ x i < origin i + w}`. -/
def hypercube (origin : Fin d → ℤ) (w : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (origin i) (origin i + (w : ℤ))

/-- Definitional expansion of `hypercube`. -/
theorem hypercube_def (origin : Fin d → ℤ) (w : ℕ) :
    hypercube origin w = Fintype.piFinset fun i ↦ Finset.Ico (origin i) (origin i + (w : ℤ)) := by
  rfl

@[grind =]
theorem mem_hypercube_iff {origin x : Fin d → ℤ} {w : ℕ} :
    x ∈ hypercube origin w ↔ ∀ i : Fin d, origin i ≤ x i ∧ x i < origin i + (w : ℤ) := by
  simp only [hypercube, Fintype.mem_piFinset, Finset.mem_Ico]

/-- A `w`-wide hypercube in `ℤ^d` has cardinality `w ^ d`. -/
@[simp, grind =]
theorem card_hypercube (origin : Fin d → ℤ) (w : ℕ) :
    (hypercube origin w).card = w ^ d := by
  simp only [hypercube, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every hypercube of positive width is nonempty. -/
theorem hypercube_nonempty (origin : Fin d → ℤ) {w : ℕ} (hw : 0 < w) :
    (hypercube origin w).Nonempty :=
  ⟨origin, mem_hypercube_iff.mpr fun i ↦ ⟨le_rfl, by omega⟩⟩

/-- Translating a hypercube by `r` shifts its anchor `origin` to `origin + r`. -/
@[simp, grind =]
theorem translateDomain_hypercube (r origin : Fin d → ℤ) (w : ℕ) :
    translateDomain r (hypercube origin w) = hypercube (origin + r) w := by
  ext x
  simp only [mem_translateDomain_iff, mem_hypercube_iff, Pi.sub_apply, Pi.add_apply]
  exact forall_congr' fun _ ↦ by omega

/-- Every finite domain `D ⊆ ℤ^d` is contained in some hypercube of positive width. -/
theorem exists_hypercube_supset (D : Finset (Fin d → ℤ)) :
    ∃ origin : Fin d → ℤ, ∃ w : ℕ, 0 < w ∧ D ⊆ hypercube origin w := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨0, 1, Nat.one_pos, Finset.empty_subset _⟩
  · let lo : Fin d → ℤ := fun i ↦ (D.image fun x ↦ x i).min' (hD.image _)
    let hi : Fin d → ℤ := fun i ↦ (D.image fun x ↦ x i).max' (hD.image _)
    let span : Fin d → ℕ := fun i ↦ (hi i - lo i).toNat + 1
    let w : ℕ := Finset.univ.sup span + 1
    refine ⟨lo, w, Nat.succ_pos _, fun x hx ↦ mem_hypercube_iff.mpr fun i ↦ ?_⟩
    have hmem : x i ∈ D.image (fun y ↦ y i) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hlo : lo i ≤ x i := Finset.min'_le _ _ hmem
    have hhi : x i ≤ hi i := Finset.le_max' _ _ hmem
    have hspan : span i ≤ Finset.univ.sup span := Finset.le_sup (Finset.mem_univ i)
    have htoNat : ((hi i - lo i).toNat : ℤ) = hi i - lo i := Int.toNat_of_nonneg (by omega)
    have hspan_le : (span i : ℤ) ≤ (w : ℤ) := by exact_mod_cast le_trans hspan (Nat.le_succ _)
    have hspan_eq : (span i : ℤ) = hi i - lo i + 1 := by
      change (((hi i - lo i).toNat + 1 : ℕ) : ℤ) = hi i - lo i + 1; omega
    exact ⟨hlo, by omega⟩

/-- The `q`-th `n`-wide subcube inside a `(k * n)`-wide hypercube anchored at `origin`. -/
def hypercubeSubcube {k : ℕ} (origin : Fin d → ℤ) (n : ℕ) (q : Fin d → Fin k) :
    Finset (Fin d → ℤ) :=
  hypercube (origin + fun i ↦ (q i : ℤ) * (n : ℤ)) n

/-- Definitional expansion of `hypercubeSubcube`. -/
theorem hypercubeSubcube_def {k : ℕ} (origin : Fin d → ℤ) (n : ℕ) (q : Fin d → Fin k) :
    hypercubeSubcube origin n q = hypercube (origin + fun i ↦ (q i : ℤ) * (n : ℤ)) n := by rfl

@[grind =]
theorem mem_hypercubeSubcube_iff {k : ℕ} {origin x : Fin d → ℤ} {n : ℕ} {q : Fin d → Fin k} :
    x ∈ hypercubeSubcube origin n q ↔
      ∀ i : Fin d,
        origin i + (q i : ℤ) * (n : ℤ) ≤ x i ∧
          x i < origin i + (q i : ℤ) * (n : ℤ) + (n : ℤ) := by
  simp only [hypercubeSubcube, mem_hypercube_iff, Pi.add_apply]

@[simp, grind =]
theorem card_hypercubeSubcube {k : ℕ} (origin : Fin d → ℤ) (n : ℕ) (q : Fin d → Fin k) :
    (hypercubeSubcube origin n q).card = n ^ d := card_hypercube _ _

/-- A `(k * n)`-wide hypercube is the union of its `k ^ d` subcubes of width `n`. -/
theorem hypercube_mul_eq_biUnion_subcube (origin : Fin d → ℤ) (k n : ℕ) :
    hypercube origin (k * n) =
      (Finset.univ : Finset (Fin d → Fin k)).biUnion (hypercubeSubcube origin n) := by
  ext x
  simp only [mem_hypercube_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_hypercubeSubcube_iff]
  constructor
  · intro hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      · have h0 := hx ⟨0, hd⟩
        simp only [Nat.mul_zero, Nat.cast_zero, add_zero] at h0; omega
    · have hq : ∀ i : Fin d, (x i - origin i).toNat / n < k := by
        intro i
        have hi := hx i
        have htoNat : ((x i - origin i).toNat : ℤ) = x i - origin i :=
          Int.toNat_of_nonneg (by omega)
        have hlt : (x i - origin i).toNat < k * n := by
          have hcast : ((x i - origin i).toNat : ℤ) < ((k * n : ℕ) : ℤ) := by omega
          exact_mod_cast hcast
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      refine ⟨fun i ↦ ⟨(x i - origin i).toNat / n, hq i⟩, fun i ↦ ?_⟩
      have hi := hx i
      have htoNat : ((x i - origin i).toNat : ℤ) = x i - origin i :=
        Int.toNat_of_nonneg (by omega)
      have hdiv : ((n : ℤ) * (((x i - origin i).toNat / n : ℕ) : ℤ)) +
          (((x i - origin i).toNat % n : ℕ) : ℤ) = x i - origin i := by
        have h1 : (((n * ((x i - origin i).toNat / n) + (x i - origin i).toNat % n : ℕ)) : ℤ) =
            ((x i - origin i).toNat : ℤ) := by exact_mod_cast Nat.div_add_mod _ n
        rw [Nat.cast_add, Nat.cast_mul] at h1
        linarith
      have hmod_lt : (((x i - origin i).toNat % n : ℕ) : ℤ) < (n : ℤ) := by
        exact_mod_cast Nat.mod_lt (x i - origin i).toNat hn
      have hmod_ge : (0 : ℤ) ≤ (((x i - origin i).toNat % n : ℕ) : ℤ) := Int.natCast_nonneg _
      have hcomm : ((((x i - origin i).toNat / n : ℕ) : ℤ) * (n : ℤ)) =
          (n : ℤ) * (((x i - origin i).toNat / n : ℕ) : ℤ) := mul_comm _ _
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨q, hq⟩ i
    have hi := hq i
    have hqi_lt : (q i : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast (q i).isLt
    have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
    have hmul_nonneg : (0 : ℤ) ≤ (q i : ℤ) * (n : ℤ) := mul_nonneg (Int.natCast_nonneg _) hn_nonneg
    have hmul_le : ((q i : ℤ) + 1) * (n : ℤ) ≤ (k : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_right hqi_lt hn_nonneg
    have hcast : ((k * n : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) := Nat.cast_mul k n
    exact ⟨by linarith, by nlinarith⟩

/-- Distinct `n`-wide subcubes in the grid decomposition of a `(k * n)`-wide hypercube are
pairwise disjoint. -/
theorem pairwiseDisjoint_hypercubeSubcube {k : ℕ} (origin : Fin d → ℤ) (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → Fin k)) (hypercubeSubcube origin n) := by
  intro q₁ _ q₂ _ hne
  change Disjoint (hypercubeSubcube origin n q₁) (hypercubeSubcube origin n q₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i : Fin d, q₁ i ≠ q₂ i := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 := (mem_hypercubeSubcube_iff.mp hx₁) i
  have h2 := (mem_hypercubeSubcube_iff.mp hx₂) i
  have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hmul : ((q₁ i : ℤ) + 1) * (n : ℤ) ≤ (q₂ i : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hn_nonneg
    linarith
  · have hmul : ((q₂ i : ℤ) + 1) * (n : ℤ) ≤ (q₁ i : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hn_nonneg
    linarith

/-- The `ℓ^∞` closed ball of radius `r` centered at `0` in `ℤ^d`:
`{v ∈ ℤ^d | ∀ i, -r ≤ v i ∧ v i ≤ r}`. -/
def radiusBall (r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)

/-- Definitional expansion of `radiusBall`. -/
theorem radiusBall_def (r : ℕ) :
    radiusBall (d := d) r = Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ) := by rfl

@[grind =]
theorem mem_radiusBall_iff {r : ℕ} {v : Fin d → ℤ} :
    v ∈ radiusBall r ↔ ∀ i : Fin d, -(r : ℤ) ≤ v i ∧ v i ≤ (r : ℤ) := by
  simp only [radiusBall, Fintype.mem_piFinset, Finset.mem_Icc]

theorem zero_mem_radiusBall (r : ℕ) : (0 : Fin d → ℤ) ∈ radiusBall r :=
  mem_radiusBall_iff.mpr fun _ ↦ by simp only [Pi.zero_apply]; omega

@[grind =]
theorem neg_mem_radiusBall_iff {r : ℕ} {v : Fin d → ℤ} :
    -v ∈ radiusBall r ↔ v ∈ radiusBall r := by
  simp only [mem_radiusBall_iff, Pi.neg_apply]
  exact forall_congr' fun _ ↦ by omega

/-- Monotonicity of `radiusBall` in the radius. -/
theorem radiusBall_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    radiusBall (d := d) r₁ ⊆ radiusBall r₂ := fun _ hv ↦
  mem_radiusBall_iff.mpr fun i ↦ by have hi := mem_radiusBall_iff.mp hv i; omega

/-- Every finite subset of `ℤ^d` is contained in `radiusBall r` for some `r : ℕ`. -/
theorem exists_radiusBall_supset (D : Finset (Fin d → ℤ)) :
    ∃ r : ℕ, D ⊆ radiusBall r := by
  let r : ℕ := D.sup fun x ↦ Finset.univ.sup fun i ↦ (x i).natAbs
  refine ⟨r, fun x hx ↦ mem_radiusBall_iff.mpr fun i ↦ ?_⟩
  have h1 : (x i).natAbs ≤ Finset.univ.sup (fun j : Fin d ↦ (x j).natAbs) :=
    Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)
  have h2 : Finset.univ.sup (fun j : Fin d ↦ (x j).natAbs) ≤ r :=
    Finset.le_sup (f := fun y : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (y j).natAbs) hx
  have habs : |x i| ≤ (r : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast le_trans h1 h2
  exact abs_le.mp habs

/-- The concentric inner hypercube obtained by trimming margin `r` from every face of
`hypercube origin w`. Meaningful when `2 * r ≤ w`. -/
def innerHypercube (origin : Fin d → ℤ) (w r : ℕ) : Finset (Fin d → ℤ) :=
  hypercube (origin + fun _ ↦ (r : ℤ)) (w - 2 * r)

/-- Definitional expansion of `innerHypercube`. -/
theorem innerHypercube_def (origin : Fin d → ℤ) (w r : ℕ) :
    innerHypercube origin w r = hypercube (origin + fun _ ↦ (r : ℤ)) (w - 2 * r) := by rfl

@[grind =]
theorem mem_innerHypercube_iff {origin x : Fin d → ℤ} {w r : ℕ} :
    x ∈ innerHypercube origin w r ↔
      ∀ i : Fin d, origin i + (r : ℤ) ≤ x i ∧
        x i < origin i + (r : ℤ) + ((w - 2 * r : ℕ) : ℤ) := by
  simp only [innerHypercube, mem_hypercube_iff, Pi.add_apply]

@[simp, grind =]
theorem card_innerHypercube (origin : Fin d → ℤ) (w r : ℕ) :
    (innerHypercube origin w r).card = (w - 2 * r) ^ d := card_hypercube _ _

/-- The inner hypercube of margin `r` is contained in the outer hypercube when `2 * r ≤ w`. -/
theorem innerHypercube_subset (origin : Fin d → ℤ) {w r : ℕ} (hwr : 2 * r ≤ w) :
    innerHypercube origin w r ⊆ hypercube origin w := fun _ hx ↦
  mem_hypercube_iff.mpr fun i ↦ by
    have hi := mem_innerHypercube_iff.mp hx i
    have hsub : ((w - 2 * r : ℕ) : ℤ) = (w : ℤ) - 2 * (r : ℤ) := by omega
    omega

/-- Adding any vector from `radiusBall r` to a point in `innerHypercube origin w r` remains
inside `hypercube origin w`, provided `2 * r ≤ w`. -/
theorem add_mem_hypercube_of_mem_innerHypercube {origin x v : Fin d → ℤ} {w r : ℕ}
    (hwr : 2 * r ≤ w) (hx : x ∈ innerHypercube origin w r) (hv : v ∈ radiusBall r) :
    x + v ∈ hypercube origin w :=
  mem_hypercube_iff.mpr fun i ↦ by
    have hxi := mem_innerHypercube_iff.mp hx i
    have hvi := mem_radiusBall_iff.mp hv i
    have hsub : ((w - 2 * r : ℕ) : ℤ) = (w : ℤ) - 2 * (r : ℤ) := by omega
    simp only [Pi.add_apply]; omega

end HypercubesAndBalls

/-! ### Recurrence and uniform recurrence of configurations -/

section Recurrence

variable {d : ℕ} {S T : Type*}

/-- A configuration `c : (Fin d → ℤ) → S` is recurrent if every finite nonempty pattern
occurring in `c` has a translated copy on a distinct domain `E ≠ D`. -/
def IsRecurrentConf (c : (Fin d → ℤ) → S) : Prop :=
  ∀ D : Finset (Fin d → ℤ), D.Nonempty →
    ∃ E : Finset (Fin d → ℤ), D ≠ E ∧ IsTranslatedCopy (restrictPattern c D) (restrictPattern c E)

/-- Definitional expansion of `IsRecurrentConf`. -/
theorem isRecurrentConf_def (c : (Fin d → ℤ) → S) :
    IsRecurrentConf c ↔
      ∀ D : Finset (Fin d → ℤ), D.Nonempty →
        ∃ E : Finset (Fin d → ℤ),
          D ≠ E ∧ IsTranslatedCopy (restrictPattern c D) (restrictPattern c E) := Iff.rfl

/-- Recurrence in terms of nonzero translation vectors: every finite nonempty domain `D` admits
some `r ≠ 0` such that `c (x + r) = c x` for all `x ∈ D`. -/
theorem isRecurrentConf_iff (c : (Fin d → ℤ) → S) :
    IsRecurrentConf c ↔
      ∀ D : Finset (Fin d → ℤ), D.Nonempty →
        ∃ r : Fin d → ℤ, r ≠ 0 ∧ ∀ x ∈ D, c (x + r) = c x := by
  constructor
  · intro hc D hD
    obtain ⟨E, hDE, hcopy⟩ := hc D hD
    obtain ⟨r, rfl, hmatch⟩ := (isTranslatedCopy_restrictPattern_iff c D E).mp hcopy
    exact ⟨r, fun hr0 ↦ hDE (by rw [hr0, translateDomain_zero]), fun x hx ↦ (hmatch x hx).symm⟩
  · intro hc D hD
    obtain ⟨r, hr, hmatch⟩ := hc D hD
    refine ⟨translateDomain r D, fun hEq ↦ hr ((translateDomain_eq_self_iff hD).mp hEq.symm),
      (isTranslatedCopy_restrictPattern_iff c D _).mpr ⟨r, rfl, fun x hx ↦ (hmatch x hx).symm⟩⟩

/-- In a recurrent configuration, every finite nonempty pattern occurs at infinitely many
translation offsets `r ∈ ℤ^d`. -/
theorem IsRecurrentConf.infinite_occurrences {c : (Fin d → ℤ) → S} (hc : IsRecurrentConf c)
    {D : Finset (Fin d → ℤ)} (hD : D.Nonempty) :
    {r : Fin d → ℤ | ∀ x ∈ D, c (x + r) = c x}.Infinite := by
  intro hfin
  classical
  let F : Finset (Fin d → ℤ) := hfin.toFinset
  have h0F : (0 : Fin d → ℤ) ∈ F := hfin.mem_toFinset.mpr fun x _ ↦ by simp
  let B : Finset (Fin d → ℤ) := F.biUnion fun r ↦ translateDomain r D
  have hB : B.Nonempty := by
    obtain ⟨x, hx⟩ := hD
    exact ⟨x, Finset.mem_biUnion.mpr ⟨0, h0F, by simpa using hx⟩⟩
  obtain ⟨s, hs0, hs⟩ := (isRecurrentConf_iff c).mp hc B hB
  refine not_closed_add_nonzero ⟨0, h0F⟩ hs0 fun r hr ↦ ?_
  rw [Set.Finite.mem_toFinset] at hr ⊢
  intro x hx
  have hxrB : x + r ∈ B :=
    Finset.mem_biUnion.mpr ⟨r, hfin.mem_toFinset.mpr hr, add_mem_translateDomain_iff.mpr hx⟩
  calc c (x + (r + s)) = c (x + r + s) := by rw [add_assoc]
    _ = c (x + r) := hs (x + r) hxrB
    _ = c x := hr x hx

/-- In a recurrent configuration, every finite nonempty pattern admits arbitrarily many
pairwise disjoint translated copies. -/
theorem IsRecurrentConf.exists_pairwiseDisjoint_copies {c : (Fin d → ℤ) → S}
    (hc : IsRecurrentConf c) {D : Finset (Fin d → ℤ)} (hD : D.Nonempty) (m : ℕ) :
    ∃ f : Fin m → (Fin d → ℤ),
      (∀ a : Fin m, ∀ x ∈ D, c (x + f a) = c x) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun a ↦ translateDomain (f a) D) := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
  | succ m ih =>
    obtain ⟨f, hmatch, hdisj⟩ := ih
    let prev : Finset (Fin d → ℤ) :=
      (Finset.univ : Finset (Fin m)).biUnion fun a ↦ translateDomain (f a) D
    let bad : Finset (Fin d → ℤ) := prev.biUnion fun y ↦ D.image fun x ↦ y - x
    obtain ⟨r, hr_occ, hr_not_bad⟩ := ((hc.infinite_occurrences hD).sdiff bad.finite_toSet).nonempty
    have hnot : ∀ j : Fin m, Disjoint (translateDomain (f j) D) (translateDomain r D) := by
      intro j
      rw [Finset.disjoint_left]
      intro y hyj hyr
      apply hr_not_bad
      rw [Finset.mem_coe]
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hyj⟩,
        Finset.mem_image.mpr ⟨y - r, mem_translateDomain_iff.mp hyr, by abel⟩⟩
    let g : Fin (m + 1) → (Fin d → ℤ) := fun a ↦ if h : a.1 < m then f ⟨a.1, h⟩ else r
    refine ⟨g, fun a x hx ↦ ?_, fun a _ b _ hab ↦ ?_⟩
    · dsimp only [g]
      split_ifs with h
      · exact hmatch ⟨a.1, h⟩ x hx
      · exact hr_occ x hx
    · change Disjoint (translateDomain (g a) D) (translateDomain (g b) D)
      dsimp only [g]
      split_ifs with ha hb hb
      · have hne : (⟨a.1, ha⟩ : Fin m) ≠ ⟨b.1, hb⟩ := fun h ↦ hab (Fin.ext (Fin.mk.inj h))
        exact hdisj (Set.mem_univ _) (Set.mem_univ _) hne
      · exact hnot ⟨a.1, ha⟩
      · exact (hnot ⟨b.1, hb⟩).symm
      · exact absurd (Fin.ext (by omega)) hab

/-- Recurrence is preserved under pointwise post-composition by any symbol map `α : S → T`. -/
theorem IsRecurrentConf.comp {c : (Fin d → ℤ) → S} (hc : IsRecurrentConf c) (α : S → T) :
    IsRecurrentConf (α ∘ c) := by
  rw [isRecurrentConf_iff] at hc ⊢
  intro D hD
  obtain ⟨r, hr, hmatch⟩ := hc D hD
  exact ⟨r, hr, fun x hx ↦ congrArg α (hmatch x hx)⟩

/-- A configuration `c : (Fin d → ℤ) → S` is uniformly recurrent if every finite pattern `c|_D`
admits a width `w > 0` such that every `w`-wide hypercube contains a translated copy of `c|_D`. -/
def IsUniformlyRecurrentConf (c : (Fin d → ℤ) → S) : Prop :=
  ∀ D : Finset (Fin d → ℤ), ∃ w : ℕ, 0 < w ∧
    ∀ origin : Fin d → ℤ, ∃ r : Fin d → ℤ,
      translateDomain r D ⊆ hypercube origin w ∧ ∀ x ∈ D, c (x + r) = c x

/-- Definitional expansion of `IsUniformlyRecurrentConf`. -/
theorem isUniformlyRecurrentConf_def (c : (Fin d → ℤ) → S) :
    IsUniformlyRecurrentConf c ↔
      ∀ D : Finset (Fin d → ℤ), ∃ w : ℕ, 0 < w ∧
        ∀ origin : Fin d → ℤ, ∃ r : Fin d → ℤ,
          translateDomain r D ⊆ hypercube origin w ∧ ∀ x ∈ D, c (x + r) = c x := Iff.rfl

/-- In positive dimension `0 < d`, every uniformly recurrent configuration is recurrent. -/
theorem IsUniformlyRecurrentConf.isRecurrentConf {c : (Fin d → ℤ) → S} (hd : 0 < d)
    (hc : IsUniformlyRecurrentConf c) :
    IsRecurrentConf c := by
  rw [isRecurrentConf_iff]
  intro D hD
  obtain ⟨w, _, hw⟩ := hc D
  obtain ⟨x₀, hx₀⟩ := hD
  let i₀ : Fin d := ⟨0, hd⟩
  let origin : Fin d → ℤ := fun i ↦ if i = i₀ then x₀ i₀ + 1 else 0
  obtain ⟨r, hsub, hmatch⟩ := hw origin
  refine ⟨r, fun hr0 ↦ ?_, hmatch⟩
  have hmem : x₀ ∈ hypercube origin w := by
    have := hsub (add_mem_translateDomain_iff.mpr hx₀)
    simpa [hr0] using this
  have hle := (mem_hypercube_iff.mp hmem i₀).1
  simp only [origin, ↓reduceIte] at hle; omega

/-- Uniform recurrence is preserved under pointwise post-composition by any symbol map
`α : S → T`. -/
theorem IsUniformlyRecurrentConf.comp {c : (Fin d → ℤ) → S} (hc : IsUniformlyRecurrentConf c)
    (α : S → T) :
    IsUniformlyRecurrentConf (α ∘ c) := by
  intro D
  obtain ⟨w, hwpos, hw⟩ := hc D
  refine ⟨w, hwpos, fun origin ↦ ?_⟩
  obtain ⟨r, hsub, hmatch⟩ := hw origin
  exact ⟨r, hsub, fun x hx ↦ congrArg α (hmatch x hx)⟩

end Recurrence

/-! ### Difference sets, asymptoticity, state support, pre-injectivity, and surjunctivity -/

section AsymptoticAndPreInjective

variable {d : ℕ} {S : Type*}

/-- The difference set `{x ∈ ℤ^d | c x ≠ e x}` of two configurations `c, e : (Fin d → ℤ) → S`. -/
@[expose] def diffSet (c e : (Fin d → ℤ) → S) : Set (Fin d → ℤ) := {x | c x ≠ e x}

/-- Definitional expansion of `diffSet`. -/
theorem diffSet_def (c e : (Fin d → ℤ) → S) : diffSet c e = {x | c x ≠ e x} := rfl

@[simp, grind =]
theorem mem_diffSet_iff {c e : (Fin d → ℤ) → S} {x : Fin d → ℤ} :
    x ∈ diffSet c e ↔ c x ≠ e x := Iff.rfl

@[simp, grind =]
theorem diffSet_self (c : (Fin d → ℤ) → S) : diffSet c c = ∅ := by ext x; simp

theorem diffSet_comm (c e : (Fin d → ℤ) → S) : diffSet c e = diffSet e c := by
  ext x; exact ne_comm

/-- Two configurations `c, e : (Fin d → ℤ) → S` are asymptotic if their difference set is
finite. -/
@[expose] def AreAsymptotic (c e : (Fin d → ℤ) → S) : Prop := (diffSet c e).Finite

/-- Definitional expansion of `AreAsymptotic`. -/
theorem areAsymptotic_def (c e : (Fin d → ℤ) → S) :
    AreAsymptotic c e ↔ (diffSet c e).Finite := Iff.rfl

@[simp, grind =]
theorem areAsymptotic_iff (c e : (Fin d → ℤ) → S) :
    AreAsymptotic c e ↔ {x : Fin d → ℤ | c x ≠ e x}.Finite := Iff.rfl

theorem AreAsymptotic.refl (c : (Fin d → ℤ) → S) : AreAsymptotic c c := by simp [AreAsymptotic]

theorem AreAsymptotic.symm {c e : (Fin d → ℤ) → S} (h : AreAsymptotic c e) :
    AreAsymptotic e c := by rwa [AreAsymptotic, diffSet_comm]

theorem AreAsymptotic.trans {c₁ c₂ c₃ : (Fin d → ℤ) → S}
    (h₁₂ : AreAsymptotic c₁ c₂) (h₂₃ : AreAsymptotic c₂ c₃) :
    AreAsymptotic c₁ c₃ := by
  refine (h₁₂.union h₂₃).subset fun x hx ↦ ?_
  by_contra h
  simp only [Set.mem_union, mem_diffSet_iff, not_or, not_ne_iff] at h
  exact hx (h.1.trans h.2)

/-- Two configurations are asymptotic if and only if they agree outside some finite domain `D`. -/
theorem areAsymptotic_iff_exists_finset (c e : (Fin d → ℤ) → S) :
    AreAsymptotic c e ↔ ∃ D : Finset (Fin d → ℤ), ∀ x ∉ D, c x = e x := by
  refine ⟨fun h ↦ ⟨h.toFinset, fun x hx ↦ ?_⟩, fun ⟨D, hD⟩ ↦ D.finite_toSet.subset fun x hx ↦ ?_⟩
  · by_contra hne; exact hx (h.mem_toFinset.mpr hne)
  · by_contra hxD; exact hx (hD x hxD)

/-- The `q`-support `{x ∈ ℤ^d | c x ≠ q}` of a configuration `c` relative to a quiescent state
`q : S`. -/
def stateSupport (q : S) (c : (Fin d → ℤ) → S) : Set (Fin d → ℤ) := {x | c x ≠ q}

/-- Definitional expansion of `stateSupport`. -/
theorem stateSupport_def (q : S) (c : (Fin d → ℤ) → S) :
    stateSupport q c = {x | c x ≠ q} := by rfl

@[simp, grind =]
theorem mem_stateSupport_iff {q : S} {c : (Fin d → ℤ) → S} {x : Fin d → ℤ} :
    x ∈ stateSupport q c ↔ c x ≠ q := Iff.rfl

/-- Any two configurations whose `q`-supports lie inside the same finite domain `D` are
asymptotic. -/
theorem areAsymptotic_of_stateSupport_subset {q : S} {c e : (Fin d → ℤ) → S}
    {D : Finset (Fin d → ℤ)} (hc : stateSupport q c ⊆ (D : Set (Fin d → ℤ)))
    (he : stateSupport q e ⊆ (D : Set (Fin d → ℤ))) :
    AreAsymptotic c e := by
  rw [areAsymptotic_iff_exists_finset]
  refine ⟨D, fun x hxD ↦ ?_⟩
  have hcx : c x = q := by by_contra hne; exact hxD (hc hne)
  have hex : e x = q := by by_contra hne; exact hxD (he hne)
  exact hcx.trans hex.symm

/-- A map `H` on configurations is pre-injective if it is injective on every pair of asymptotic
configurations. -/
@[expose] def IsPreInjective (H : ((Fin d → ℤ) → S) → ((Fin d → ℤ) → S)) : Prop :=
  ∀ c e : (Fin d → ℤ) → S, AreAsymptotic c e → H c = H e → c = e

/-- Definitional expansion of `IsPreInjective`. -/
theorem isPreInjective_def (H : ((Fin d → ℤ) → S) → ((Fin d → ℤ) → S)) :
    IsPreInjective H ↔ ∀ c e : (Fin d → ℤ) → S, AreAsymptotic c e → H c = H e → c = e := Iff.rfl

/-- Contrapositive formulation of pre-injectivity: distinct asymptotic configurations have
distinct images under `H`. -/
theorem isPreInjective_iff_ne (H : ((Fin d → ℤ) → S) → ((Fin d → ℤ) → S)) :
    IsPreInjective H ↔ ∀ c e : (Fin d → ℤ) → S, AreAsymptotic c e → c ≠ e → H c ≠ H e :=
  ⟨fun h c e ha hne heq ↦ hne (h c e ha heq),
   fun h c e ha heq ↦ by by_contra hne; exact h c e ha hne heq⟩

/-- Every injective map on configurations is pre-injective. -/
theorem IsPreInjective.of_injective {H : ((Fin d → ℤ) → S) → ((Fin d → ℤ) → S)}
    (hH : Function.Injective H) : IsPreInjective H :=
  fun _ _ _ heq ↦ hH heq

/-- A map `H` on configurations is surjunctive if injectivity implies surjectivity. -/
def IsSurjunctiveMap (H : ((Fin d → ℤ) → S) → ((Fin d → ℤ) → S)) : Prop :=
  Function.Injective H → Function.Surjective H

/-- Definitional expansion of `IsSurjunctiveMap`. -/
theorem isSurjunctiveMap_def (H : ((Fin d → ℤ) → S) → ((Fin d → ℤ) → S)) :
    IsSurjunctiveMap H ↔ (Function.Injective H → Function.Surjective H) := Iff.rfl

end AsymptoticAndPreInjective

/-! ### Non-uniform cellular automata -/

section NonUniformCA

variable {d m : ℕ} {S T : Type*}

/-- The neighbourhood `N(x) = {x + N j | j : Fin m}` of a single cell `x ∈ ℤ^d`. -/
def nbhdCell (N : Fin m → (Fin d → ℤ)) (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image fun j ↦ x + N j

/-- Definitional expansion of `nbhdCell`. -/
theorem nbhdCell_def (N : Fin m → (Fin d → ℤ)) (x : Fin d → ℤ) :
    nbhdCell N x = Finset.univ.image fun j ↦ x + N j := by rfl

@[grind =]
theorem mem_nbhdCell_iff {N : Fin m → (Fin d → ℤ)} {x y : Fin d → ℤ} :
    y ∈ nbhdCell N x ↔ ∃ j : Fin m, x + N j = y := by
  simp only [nbhdCell, Finset.mem_image, Finset.mem_univ, true_and]

/-- The neighbourhood `N(D) = ⋃_{x ∈ D} N(x)` of a finite domain `D ⊆ ℤ^d`. -/
def nbhdDomain (N : Fin m → (Fin d → ℤ)) (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  D.biUnion (nbhdCell N)

/-- Definitional expansion of `nbhdDomain`. -/
theorem nbhdDomain_def (N : Fin m → (Fin d → ℤ)) (D : Finset (Fin d → ℤ)) :
    nbhdDomain N D = D.biUnion (nbhdCell N) := by rfl

@[grind =]
theorem mem_nbhdDomain_iff {N : Fin m → (Fin d → ℤ)} {D : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ nbhdDomain N D ↔ ∃ x ∈ D, ∃ j : Fin m, x + N j = y := by
  simp only [nbhdDomain, Finset.mem_biUnion, mem_nbhdCell_iff]

/-- Translating a domain commutes with taking its neighbourhood `nbhdDomain N`. -/
@[simp, grind =]
theorem nbhdDomain_translateDomain (N : Fin m → (Fin d → ℤ)) (r : Fin d → ℤ)
    (D : Finset (Fin d → ℤ)) :
    nbhdDomain N (translateDomain r D) = translateDomain r (nbhdDomain N D) := by
  ext y
  simp only [mem_nbhdDomain_iff, mem_translateDomain_iff]
  constructor
  · rintro ⟨x, hx, j, rfl⟩
    exact ⟨x - r, hx, j, by abel⟩
  · rintro ⟨x, hx, j, hEq⟩
    refine ⟨x + r, by simpa using hx, j, ?_⟩
    calc x + r + N j = x + N j + r := by abel
      _ = y - r + r := by rw [hEq]
      _ = y := sub_add_cancel y r

/-- Monotonicity of `nbhdDomain N` with respect to domain inclusion. -/
theorem nbhdDomain_mono (N : Fin m → (Fin d → ℤ)) {D₁ D₂ : Finset (Fin d → ℤ)} (h : D₁ ⊆ D₂) :
    nbhdDomain N D₁ ⊆ nbhdDomain N D₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A $d$-dimensional non-uniform cellular automaton (NUCA) with state alphabet `S`,
`m`-element neighbourhood offset tuple `nbhd : Fin m → (Fin d → ℤ)`, and local rule
distribution `ruleDist : (Fin d → ℤ) → (Fin m → S) → S`. -/
@[ext]
structure NonUniformCA (d m : ℕ) (S : Type*) where
  /-- The ordered tuple of `m` neighbourhood offset vectors in `ℤ^d`. -/
  nbhd : Fin m → (Fin d → ℤ)
  /-- The local rule assigned to each cell `x ∈ ℤ^d`. -/
  ruleDist : (Fin d → ℤ) → (Fin m → S) → S

/-- Construct a `NonUniformCA` from a neighbourhood `nbhd`, a rule-template configuration
`τ : (Fin d → ℤ) → T`, and an assignment `α : T → (Fin m → S) → S` of local rules to templates. -/
def NonUniformCA.ofTemplate (nbhd : Fin m → (Fin d → ℤ)) (τ : (Fin d → ℤ) → T)
    (α : T → (Fin m → S) → S) : NonUniformCA d m S :=
  ⟨nbhd, α ∘ τ⟩

/-- Definitional expansion of `NonUniformCA.ofTemplate`. -/
theorem NonUniformCA.ofTemplate_def (nbhd : Fin m → (Fin d → ℤ)) (τ : (Fin d → ℤ) → T)
    (α : T → (Fin m → S) → S) :
    NonUniformCA.ofTemplate nbhd τ α = ⟨nbhd, α ∘ τ⟩ := by rfl

@[simp, grind =]
theorem NonUniformCA.ofTemplate_nbhd (nbhd : Fin m → (Fin d → ℤ)) (τ : (Fin d → ℤ) → T)
    (α : T → (Fin m → S) → S) :
    (NonUniformCA.ofTemplate nbhd τ α).nbhd = nbhd := by rfl

@[simp, grind =]
theorem NonUniformCA.ofTemplate_ruleDist (nbhd : Fin m → (Fin d → ℤ)) (τ : (Fin d → ℤ) → T)
    (α : T → (Fin m → S) → S) :
    (NonUniformCA.ofTemplate nbhd τ α).ruleDist = α ∘ τ := by rfl

/-- The global update rule `H_θ : S^(ℤ^d) → S^(ℤ^d)` of a non-uniform cellular automaton `A`. -/
def NonUniformCA.globalRule (A : NonUniformCA d m S) (c : (Fin d → ℤ) → S) : (Fin d → ℤ) → S :=
  fun x ↦ A.ruleDist x fun j ↦ c (x + A.nbhd j)

/-- Definitional expansion of `NonUniformCA.globalRule`. -/
theorem NonUniformCA.globalRule_def (A : NonUniformCA d m S) (c : (Fin d → ℤ) → S) :
    A.globalRule c = fun x ↦ A.ruleDist x fun j ↦ c (x + A.nbhd j) := by rfl

@[simp, grind =]
theorem NonUniformCA.globalRule_apply (A : NonUniformCA d m S) (c : (Fin d → ℤ) → S)
    (x : Fin d → ℤ) :
    A.globalRule c x = A.ruleDist x fun j ↦ c (x + A.nbhd j) := by rfl

/-- The partial update rule `H_{θ|D} : S^(N(D)) → S^D` of a non-uniform cellular automaton `A`
over a finite domain `D ⊆ ℤ^d`. -/
def NonUniformCA.partialRule (A : NonUniformCA d m S) (D : Finset (Fin d → ℤ))
    (p : nbhdDomain A.nbhd D → S) : D → S :=
  fun x ↦ A.ruleDist x.1 fun j ↦ p ⟨x.1 + A.nbhd j, mem_nbhdDomain_iff.mpr ⟨x.1, x.2, j, rfl⟩⟩

/-- Definitional expansion of `NonUniformCA.partialRule`. -/
theorem NonUniformCA.partialRule_def (A : NonUniformCA d m S) (D : Finset (Fin d → ℤ))
    (p : nbhdDomain A.nbhd D → S) :
    A.partialRule D p =
      fun x ↦ A.ruleDist x.1 fun j ↦
        p ⟨x.1 + A.nbhd j, mem_nbhdDomain_iff.mpr ⟨x.1, x.2, j, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem NonUniformCA.partialRule_apply (A : NonUniformCA d m S) (D : Finset (Fin d → ℤ))
    (p : nbhdDomain A.nbhd D → S) (x : D) :
    A.partialRule D p x =
      A.ruleDist x.1 fun j ↦ p ⟨x.1 + A.nbhd j, mem_nbhdDomain_iff.mpr ⟨x.1, x.2, j, rfl⟩⟩ := by
  rfl

/-- A `NonUniformCA` has radius `r` if every neighbourhood offset vector lies in `radiusBall r`. -/
def NonUniformCA.HasRadius (A : NonUniformCA d m S) (r : ℕ) : Prop :=
  ∀ j : Fin m, A.nbhd j ∈ radiusBall r

/-- Definitional expansion of `NonUniformCA.HasRadius`. -/
theorem NonUniformCA.hasRadius_def (A : NonUniformCA d m S) (r : ℕ) :
    A.HasRadius r ↔ ∀ j : Fin m, A.nbhd j ∈ radiusBall r := Iff.rfl

@[grind =]
theorem NonUniformCA.hasRadius_iff (A : NonUniformCA d m S) (r : ℕ) :
    A.HasRadius r ↔ ∀ j : Fin m, A.nbhd j ∈ radiusBall r := Iff.rfl

/-- Every `NonUniformCA` has some finite radius `r : ℕ`. -/
theorem NonUniformCA.exists_hasRadius (A : NonUniformCA d m S) :
    ∃ r : ℕ, A.HasRadius r := by
  obtain ⟨r, hr⟩ := exists_radiusBall_supset (Finset.univ.image A.nbhd)
  exact ⟨r, fun j ↦ hr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩

/-- If `A` has radius `r` and `2 * r ≤ w`, then the neighbourhood of `innerHypercube origin w r`
is contained in `hypercube origin w`. -/
theorem NonUniformCA.nbhdDomain_innerHypercube_subset {A : NonUniformCA d m S} {r : ℕ}
    (hr : A.HasRadius r) (origin : Fin d → ℤ) {w : ℕ} (hwr : 2 * r ≤ w) :
    nbhdDomain A.nbhd (innerHypercube origin w r) ⊆ hypercube origin w := by
  intro y hy
  obtain ⟨x, hx, j, rfl⟩ := mem_nbhdDomain_iff.mp hy
  exact add_mem_hypercube_of_mem_innerHypercube hwr hx (hr j)

/-- Pointwise locality: if `c₁` and `c₂` agree on `nbhdCell A.nbhd x`, then
`A.globalRule c₁ x = A.globalRule c₂ x`. -/
theorem NonUniformCA.globalRule_eq_of_eq_on_nbhdCell (A : NonUniformCA d m S)
    {c₁ c₂ : (Fin d → ℤ) → S} {x : Fin d → ℤ}
    (h : ∀ y ∈ nbhdCell A.nbhd x, c₁ y = c₂ y) :
    A.globalRule c₁ x = A.globalRule c₂ x := by
  simp only [NonUniformCA.globalRule_apply]
  exact congrArg (A.ruleDist x) (funext fun j ↦ h _ (mem_nbhdCell_iff.mpr ⟨j, rfl⟩))

/-- Radius-ball locality: if `A` has radius `r` and `c₁, c₂` agree on
`translateDomain x (radiusBall r)`, then `A.globalRule c₁ x = A.globalRule c₂ x`. -/
theorem NonUniformCA.globalRule_eq_of_eq_on_radiusBall {A : NonUniformCA d m S} {r : ℕ}
    (hr : A.HasRadius r) {c₁ c₂ : (Fin d → ℤ) → S} {x : Fin d → ℤ}
    (h : ∀ v ∈ radiusBall r, c₁ (x + v) = c₂ (x + v)) :
    A.globalRule c₁ x = A.globalRule c₂ x :=
  A.globalRule_eq_of_eq_on_nbhdCell fun _ hy ↦ by
    obtain ⟨j, rfl⟩ := mem_nbhdCell_iff.mp hy
    exact h (A.nbhd j) (hr j)

/-- Restricting the global update `A.globalRule c` to `D` equals applying the partial rule
`A.partialRule D` to the restriction of `c` to `nbhdDomain A.nbhd D`. -/
@[simp, grind =]
theorem NonUniformCA.restrictPattern_globalRule (A : NonUniformCA d m S)
    (c : (Fin d → ℤ) → S) (D : Finset (Fin d → ℤ)) :
    restrictPattern (A.globalRule c) D =
      A.partialRule D (restrictPattern c (nbhdDomain A.nbhd D)) := by rfl

/-- Local translation covariance of `globalRule`: whenever cell `x + r` carries the same local
rule as cell `x`, shifting a configuration by `r` shifts the output at `x` to `x + r`. -/
theorem NonUniformCA.globalRule_latticeShift_apply (A : NonUniformCA d m S)
    (r : Fin d → ℤ) (c : (Fin d → ℤ) → S) {x : Fin d → ℤ}
    (hrule : A.ruleDist (x + r) = A.ruleDist x) :
    A.globalRule (latticeShift r c) (x + r) = A.globalRule c x := by
  simp only [NonUniformCA.globalRule_apply, latticeShift_apply, hrule]
  exact congrArg (A.ruleDist x) (funext fun j ↦ congrArg c (by abel))

/-- Surjectivity of `A.partialRule` is invariant under translations `r` along which `A.ruleDist`
repeats its restriction to `D`. -/
theorem NonUniformCA.surjective_partialRule_translateDomain_iff (A : NonUniformCA d m S)
    {D : Finset (Fin d → ℤ)} {r : Fin d → ℤ}
    (hrule : ∀ x ∈ D, A.ruleDist (x + r) = A.ruleDist x) :
    Function.Surjective (A.partialRule (translateDomain r D)) ↔
      Function.Surjective (A.partialRule D) := by
  constructor
  · intro hsurj q
    let q' : translateDomain r D → S := fun y ↦ q ⟨y.1 - r, mem_translateDomain_iff.mp y.2⟩
    obtain ⟨p', hp'⟩ := hsurj q'
    let p : nbhdDomain A.nbhd D → S := fun z ↦
      p' ⟨z.1 + r, by rw [nbhdDomain_translateDomain]; exact add_mem_translateDomain_iff.mpr z.2⟩
    refine ⟨p, funext fun x ↦ ?_⟩
    have hval := congrFun hp' ⟨x.1 + r, add_mem_translateDomain_iff.mpr x.2⟩
    simp only [NonUniformCA.partialRule_apply, q', p, add_sub_cancel_right] at hval ⊢
    rw [← hval, hrule x.1 x.2]
    exact congrArg (A.ruleDist x.1) (funext fun j ↦ congrArg p' (Subtype.ext (by dsimp only; abel)))
  · intro hsurj q'
    let q : D → S := fun x ↦ q' ⟨x.1 + r, add_mem_translateDomain_iff.mpr x.2⟩
    obtain ⟨p, hp⟩ := hsurj q
    let p' : nbhdDomain A.nbhd (translateDomain r D) → S := fun z ↦
      p ⟨z.1 - r, mem_translateDomain_iff.mp (nbhdDomain_translateDomain A.nbhd r D ▸ z.2)⟩
    refine ⟨p', funext fun y ↦ ?_⟩
    have hy : y.1 - r ∈ D := mem_translateDomain_iff.mp y.2
    have hval := congrFun hp ⟨y.1 - r, hy⟩
    simp only [NonUniformCA.partialRule_apply, q, p', sub_add_cancel] at hval ⊢
    have hrule_y : A.ruleDist y.1 = A.ruleDist (y.1 - r) := by
      have := hrule (y.1 - r) hy; rwa [sub_add_cancel] at this
    rw [hrule_y, ← hval]
    exact congrArg (A.ruleDist (y.1 - r))
      (funext fun j ↦ congrArg p (Subtype.ext (by dsimp only; abel)))

/-- Continuity of `A.globalRule` for the product topology whenever every local rule
`A.ruleDist x : (Fin m → S) → S` is continuous. -/
@[fun_prop]
theorem NonUniformCA.continuous_globalRule_of_continuous [TopologicalSpace S]
    (A : NonUniformCA d m S) (h : ∀ x : Fin d → ℤ, Continuous (A.ruleDist x)) :
    Continuous A.globalRule :=
  continuous_pi fun x ↦ (h x).comp (continuous_pi fun j ↦ continuous_apply (x + A.nbhd j))

/-- Over a discrete state space `S`, the global update rule `A.globalRule` of every NUCA `A`
is continuous in the product topology on `(Fin d → ℤ) → S`. -/
@[fun_prop]
theorem NonUniformCA.continuous_globalRule [TopologicalSpace S] [DiscreteTopology S]
    (A : NonUniformCA d m S) :
    Continuous A.globalRule :=
  A.continuous_globalRule_of_continuous fun _ ↦ continuous_of_discreteTopology

/-- Local-to-global surjectivity over all finite domains: for a finite nonempty alphabet `S`,
`A.globalRule` is surjective if and only if every partial rule `A.partialRule D` is surjective. -/
theorem NonUniformCA.surjective_globalRule_iff_forall_surjective_partialRule
    [Finite S] [Nonempty S] (A : NonUniformCA d m S) :
    Function.Surjective A.globalRule ↔
      ∀ D : Finset (Fin d → ℤ), Function.Surjective (A.partialRule D) := by
  classical
  constructor
  · intro hsurj D p
    obtain ⟨q₀⟩ := ‹Nonempty S›
    let c : (Fin d → ℤ) → S := fun x ↦ if hx : x ∈ D then p ⟨x, hx⟩ else q₀
    obtain ⟨e, he⟩ := hsurj c
    refine ⟨restrictPattern e (nbhdDomain A.nbhd D), funext fun x ↦ ?_⟩
    have h1 := congrFun (A.restrictPattern_globalRule e D) x
    have h2 := congrFun he x.1
    simp only [restrictPattern_apply, c, x.2, ↓reduceDIte] at h1 h2
    exact h1.symm.trans h2
  · intro hlocal c
    let _ : TopologicalSpace S := ⊥
    have _ : DiscreteTopology S := ⟨rfl⟩
    have _ : T2Space S := DiscreteTopology.toT2Space
    have _ : CompactSpace S := Finite.compactSpace
    let F : ℕ → Set ((Fin d → ℤ) → S) :=
      fun k ↦ {e | ∀ x ∈ radiusBall (d := d) k, A.globalRule e x = c x}
    have hne : ∀ k : ℕ, (F k).Nonempty := by
      intro k
      obtain ⟨q₀⟩ := ‹Nonempty S›
      obtain ⟨p, hp⟩ := hlocal (radiusBall k) (restrictPattern c (radiusBall k))
      let e : (Fin d → ℤ) → S := fun y ↦
        if hy : y ∈ nbhdDomain A.nbhd (radiusBall k) then p ⟨y, hy⟩ else q₀
      refine ⟨e, fun x hx ↦ ?_⟩
      have h1 := congrFun hp ⟨x, hx⟩
      simp only [NonUniformCA.partialRule_apply, restrictPattern_apply] at h1
      rw [← h1, NonUniformCA.globalRule_apply]
      refine congrArg (A.ruleDist x) (funext fun j ↦ ?_)
      have hmem : x + A.nbhd j ∈ nbhdDomain A.nbhd (radiusBall k) :=
        mem_nbhdDomain_iff.mpr ⟨x, hx, j, rfl⟩
      simp only [e, hmem, ↓reduceDIte]
    have hclosed : ∀ k : ℕ, IsClosed (F k) := by
      intro k
      have hEq : F k = ⋂ x ∈ radiusBall (d := d) k,
          {e : (Fin d → ℤ) → S | A.globalRule e x = c x} := by ext e; simp [F]
      rw [hEq]
      exact isClosed_biInter fun x _ ↦
        isClosed_eq ((continuous_apply x).comp A.continuous_globalRule) continuous_const
    have hcompact : ∀ k : ℕ, IsCompact (F k) := fun k ↦ (hclosed k).isCompact
    have hdir : Directed (· ⊇ ·) F := fun k₁ k₂ ↦
      ⟨max k₁ k₂, fun _ he x hx ↦ he x (radiusBall_mono (le_max_left k₁ k₂) hx),
        fun _ he x hx ↦ he x (radiusBall_mono (le_max_right k₁ k₂) hx)⟩
    obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hdir hne hcompact hclosed
    refine ⟨e, funext fun x ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_radiusBall_supset ({x} : Finset (Fin d → ℤ))
    exact (Set.mem_iInter.mp he k) x (hk (Finset.mem_singleton_self x))

/-- Local-to-global surjectivity over hypercubes: for a finite nonempty alphabet `S`,
`A.globalRule` is surjective if and only if `A.partialRule (hypercube origin w)` is surjective
for every hypercube of positive width `w > 0`. -/
theorem NonUniformCA.surjective_globalRule_iff_forall_hypercube_surjective_partialRule
    [Finite S] [Nonempty S] (A : NonUniformCA d m S) :
    Function.Surjective A.globalRule ↔
      ∀ (origin : Fin d → ℤ) (w : ℕ), 0 < w →
        Function.Surjective (A.partialRule (hypercube origin w)) := by
  classical
  rw [A.surjective_globalRule_iff_forall_surjective_partialRule]
  refine ⟨fun h origin w _ ↦ h (hypercube origin w), fun h D p ↦ ?_⟩
  obtain ⟨q₀⟩ := ‹Nonempty S›
  obtain ⟨origin, w, hw, hsub⟩ := exists_hypercube_supset D
  let p' : hypercube origin w → S := fun x ↦ if hx : x.1 ∈ D then p ⟨x.1, hx⟩ else q₀
  obtain ⟨u, hu⟩ := h origin w hw p'
  let uD : nbhdDomain A.nbhd D → S := fun z ↦ u ⟨z.1, nbhdDomain_mono A.nbhd hsub z.2⟩
  refine ⟨uD, funext fun x ↦ ?_⟩
  have hval := congrFun hu ⟨x.1, hsub x.2⟩
  simp only [NonUniformCA.partialRule_apply, p', uD, x.2, ↓reduceDIte] at hval ⊢
  exact hval

end NonUniformCA

/-! ### Concrete non-vacuity and separation witnesses on `Bool` -/

section Witnesses

/-- Alternating periodic $1$-dimensional NUCA on `Bool`: identity on even cells and Boolean
negation on odd cells, with singleton self-neighbourhood `{0}`. -/
def alternatingFlipNUCA : NonUniformCA 1 1 Bool where
  nbhd := fun _ ↦ 0
  ruleDist := fun x v ↦ if x 0 % 2 = 0 then v 0 else !(v 0)

/-- Definitional expansion of `alternatingFlipNUCA`. -/
theorem alternatingFlipNUCA_def :
    alternatingFlipNUCA =
      ⟨fun _ ↦ 0, fun x v ↦ if x 0 % 2 = 0 then v 0 else !(v 0)⟩ := by rfl

@[grind =]
theorem alternatingFlipNUCA_globalRule_apply (c : (Fin 1 → ℤ) → Bool) (x : Fin 1 → ℤ) :
    alternatingFlipNUCA.globalRule c x = if x 0 % 2 = 0 then c x else !(c x) := by
  simp [alternatingFlipNUCA, NonUniformCA.globalRule_apply]

/-- The rule distribution of `alternatingFlipNUCA` is uniformly recurrent (being $2$-periodic). -/
theorem isUniformlyRecurrentConf_alternatingFlipNUCA :
    IsUniformlyRecurrentConf alternatingFlipNUCA.ruleDist := by
  intro D
  obtain ⟨origin₀, w₀, hw₀, hsub⟩ := exists_hypercube_supset D
  refine ⟨w₀ + 2, by omega, fun origin ↦ ?_⟩
  let shift₀ : ℤ := origin 0 - origin₀ 0
  let r0 : ℤ := if shift₀ % 2 = 0 then shift₀ else shift₀ + 1
  let r : Fin 1 → ℤ := fun _ ↦ r0
  have hr0_even : r0 % 2 = 0 := by dsimp only [r0]; split_ifs <;> omega
  refine ⟨r, ?_, ?_⟩
  · intro y hy
    have hy' : y - r ∈ hypercube origin₀ w₀ := hsub (mem_translateDomain_iff.mp hy)
    rw [mem_hypercube_iff] at hy' ⊢
    intro i; fin_cases i
    have h0 := hy' 0
    change origin 0 ≤ y 0 ∧ y 0 < origin 0 + ((w₀ + 2 : ℕ) : ℤ)
    simp only [Pi.sub_apply, r, r0, shift₀] at h0 ⊢
    split_ifs at h0 ⊢ <;> omega
  · intro x _
    funext v
    have hmod : (x + r) 0 % 2 = x 0 % 2 := by simp only [Pi.add_apply, r]; omega
    simp only [alternatingFlipNUCA, hmod]

/-- The rule distribution of `alternatingFlipNUCA` is recurrent. -/
theorem isRecurrentConf_alternatingFlipNUCA :
    IsRecurrentConf alternatingFlipNUCA.ruleDist :=
  isUniformlyRecurrentConf_alternatingFlipNUCA.isRecurrentConf Nat.one_pos

/-- `alternatingFlipNUCA.globalRule` is an involution on configurations. -/
theorem alternatingFlipNUCA_globalRule_involutive :
    Function.Involutive alternatingFlipNUCA.globalRule := by
  intro c; funext x; simp only [alternatingFlipNUCA_globalRule_apply]; split_ifs <;> simp

/-- `alternatingFlipNUCA.globalRule` is surjective. -/
theorem surjective_alternatingFlipNUCA :
    Function.Surjective alternatingFlipNUCA.globalRule :=
  alternatingFlipNUCA_globalRule_involutive.surjective

/-- `alternatingFlipNUCA.globalRule` is pre-injective. -/
theorem isPreInjective_alternatingFlipNUCA :
    IsPreInjective alternatingFlipNUCA.globalRule :=
  IsPreInjective.of_injective alternatingFlipNUCA_globalRule_involutive.injective

/-- Outward-shifting non-recurrent $1$-dimensional NUCA on `Bool`: cell `x` reads `x - 1` when
`x 0 ≤ 0` and `x + 1` when `x 0 > 0`, so cell `0` is never read. -/
def splitOutwardNUCA : NonUniformCA 1 2 Bool where
  nbhd := fun j ↦ if j = 0 then (fun _ ↦ -1) else (fun _ ↦ 1)
  ruleDist := fun x v ↦ if x 0 ≤ 0 then v 0 else v 1

/-- Definitional expansion of `splitOutwardNUCA`. -/
theorem splitOutwardNUCA_def :
    splitOutwardNUCA =
      ⟨fun j ↦ if j = 0 then (fun _ ↦ -1) else (fun _ ↦ 1),
        fun x v ↦ if x 0 ≤ 0 then v 0 else v 1⟩ := by rfl

@[grind =]
theorem splitOutwardNUCA_globalRule_apply (c : (Fin 1 → ℤ) → Bool) (x : Fin 1 → ℤ) :
    splitOutwardNUCA.globalRule c x =
      if x 0 ≤ 0 then c (x + fun _ ↦ -1) else c (x + fun _ ↦ 1) := by
  simp [splitOutwardNUCA, NonUniformCA.globalRule_apply]

/-- The rule distribution of `splitOutwardNUCA` is not recurrent: the transition from `x 0 ≤ 0`
to `x 0 > 0` across `{0, 1}` occurs uniquely at `0`. -/
theorem not_isRecurrentConf_splitOutwardNUCA :
    ¬ IsRecurrentConf splitOutwardNUCA.ruleDist := by
  intro hrec
  rw [isRecurrentConf_iff] at hrec
  let z0 : Fin 1 → ℤ := fun _ ↦ 0
  let z1 : Fin 1 → ℤ := fun _ ↦ 1
  obtain ⟨r, hr, hmatch⟩ := hrec {z0, z1} ⟨z0, Finset.mem_insert_self _ _⟩
  have h0 := congrFun (hmatch z0 (Finset.mem_insert_self _ _)) (fun j ↦ j = 0)
  have h1 := congrFun (hmatch z1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (fun j ↦ j = 0)
  simp only [splitOutwardNUCA, z0, z1, Pi.add_apply, zero_add] at h0 h1
  have hr0 : r 0 ≠ 0 := fun h ↦ hr (funext fun i ↦ by fin_cases i; exact h)
  split_ifs at h0 h1 <;> simp_all
  omega

/-- `splitOutwardNUCA.globalRule` is surjective. -/
theorem surjective_splitOutwardNUCA :
    Function.Surjective splitOutwardNUCA.globalRule := by
  intro c
  refine ⟨fun y ↦ if y 0 < 0 then c (y + fun _ ↦ 1) else c (y + fun _ ↦ -1), funext fun x ↦ ?_⟩
  simp only [splitOutwardNUCA_globalRule_apply, Pi.add_apply]
  split_ifs with h1 h2 h3
  · congr 1; funext i; fin_cases i; simp
  · omega
  · omega
  · congr 1; funext i; fin_cases i; simp

/-- `splitOutwardNUCA.globalRule` is not pre-injective, since flipping cell `0` does not change
the image configuration. -/
theorem not_isPreInjective_splitOutwardNUCA :
    ¬ IsPreInjective splitOutwardNUCA.globalRule := by
  intro hpre
  let c₁ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
  let c₂ : (Fin 1 → ℤ) → Bool := fun x ↦ decide (x = 0)
  have hasymp : AreAsymptotic c₁ c₂ := by
    rw [areAsymptotic_iff_exists_finset]
    refine ⟨{0}, fun x hx ↦ ?_⟩
    simp only [Finset.mem_singleton] at hx
    simp [c₁, c₂, hx]
  have heq : splitOutwardNUCA.globalRule c₁ = splitOutwardNUCA.globalRule c₂ := by
    funext x
    simp only [splitOutwardNUCA_globalRule_apply, c₁, c₂]
    split_ifs with hx
    · have hne : (x + fun _ ↦ (-1 : ℤ)) ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp only [Pi.add_apply, Pi.zero_apply] at this; omega
      simp [hne]
    · have hne : (x + fun _ ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
        have := congrFun h 0; simp only [Pi.add_apply, Pi.zero_apply] at this; omega
      simp [hne]
  have h0 := congrFun (hpre c₁ c₂ hasymp heq) 0
  simp [c₁, c₂] at h0

/-- Inward-shifting non-recurrent $1$-dimensional NUCA on `Bool`: cell `x` reads `x + 1` when
`x 0 < 0`, `x` when `x 0 = 0`, and `x - 1` when `x 0 > 0`. -/
def splitInwardNUCA : NonUniformCA 1 3 Bool where
  nbhd := fun j ↦
    if j = 0 then (fun _ ↦ -1) else if j = 1 then (fun _ ↦ 0) else (fun _ ↦ 1)
  ruleDist := fun x v ↦ if x 0 < 0 then v 2 else if x 0 = 0 then v 1 else v 0

/-- Definitional expansion of `splitInwardNUCA`. -/
theorem splitInwardNUCA_def :
    splitInwardNUCA =
      ⟨fun j ↦ if j = 0 then (fun _ ↦ -1) else if j = 1 then (fun _ ↦ 0) else (fun _ ↦ 1),
        fun x v ↦ if x 0 < 0 then v 2 else if x 0 = 0 then v 1 else v 0⟩ := by rfl

@[grind =]
theorem splitInwardNUCA_globalRule_apply (c : (Fin 1 → ℤ) → Bool) (x : Fin 1 → ℤ) :
    splitInwardNUCA.globalRule c x =
      if x 0 < 0 then c (x + fun _ ↦ 1)
      else if x 0 = 0 then c x
      else c (x + fun _ ↦ -1) := by
  have hx0 : x + (fun _ ↦ (0 : ℤ)) = x := by funext i; simp
  simp [splitInwardNUCA, NonUniformCA.globalRule_apply, hx0]

/-- The rule distribution of `splitInwardNUCA` is not recurrent: the unique cell using the
identity rule `v 1` is `0`. -/
theorem not_isRecurrentConf_splitInwardNUCA :
    ¬ IsRecurrentConf splitInwardNUCA.ruleDist := by
  intro hrec
  rw [isRecurrentConf_iff] at hrec
  obtain ⟨r, hr, hmatch⟩ := hrec {0} (Finset.singleton_nonempty 0)
  have h0 := congrFun (hmatch 0 (Finset.mem_singleton_self 0)) (fun j ↦ j = 1)
  simp only [splitInwardNUCA, zero_add, Pi.zero_apply, lt_self_iff_false, ↓reduceIte] at h0
  have hr0 : r 0 ≠ 0 := fun h ↦ hr (funext fun i ↦ by fin_cases i; exact h)
  split_ifs at h0 <;> simp_all

/-- `splitInwardNUCA.globalRule` is injective on all configurations. -/
theorem injective_splitInwardNUCA :
    Function.Injective splitInwardNUCA.globalRule := by
  intro c₁ c₂ h
  funext x
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · have hstep := congrFun h (x + fun _ ↦ -1)
    simp only [splitInwardNUCA_globalRule_apply, Pi.add_apply] at hstep
    have hneg : x 0 + -1 < 0 := by omega
    simp only [hneg, ↓reduceIte] at hstep
    have hx : (x + fun _ ↦ (-1 : ℤ)) + (fun _ ↦ 1) = x := by funext i; fin_cases i; simp
    simpa [hx] using hstep
  · have hstep := congrFun h x
    simp only [splitInwardNUCA_globalRule_apply, heq, lt_self_iff_false, ↓reduceIte] at hstep
    exact hstep
  · have hstep := congrFun h (x + fun _ ↦ 1)
    simp only [splitInwardNUCA_globalRule_apply, Pi.add_apply] at hstep
    have hnotlt : ¬ x 0 + 1 < 0 := by omega
    have hnoteq : ¬ x 0 + 1 = 0 := by omega
    simp only [hnotlt, hnoteq, ↓reduceIte] at hstep
    have hx : (x + fun _ ↦ (1 : ℤ)) + (fun _ ↦ -1) = x := by funext i; fin_cases i; simp
    simpa [hx] using hstep

/-- `splitInwardNUCA.globalRule` is pre-injective. -/
theorem isPreInjective_splitInwardNUCA :
    IsPreInjective splitInwardNUCA.globalRule :=
  IsPreInjective.of_injective injective_splitInwardNUCA

/-- `splitInwardNUCA.globalRule` is not surjective: in every image configuration, cells `0` and
`1` carry the same state `c 0`. -/
theorem not_surjective_splitInwardNUCA :
    ¬ Function.Surjective splitInwardNUCA.globalRule := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (fun x ↦ decide (x 0 = 0))
  have h0 := congrFun hc (fun _ ↦ 0)
  have h1 := congrFun hc (fun _ ↦ 1)
  simp only [splitInwardNUCA_globalRule_apply, lt_self_iff_false, ↓reduceIte, decide_true] at h0
  have h1' : c (fun _ ↦ 0) = false := by
    have hnotlt : ¬ ((1 : ℤ) < 0) := by omega
    have hnoteq : ¬ ((1 : ℤ) = 0) := by omega
    have hsum : (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ -1) = (fun _ ↦ 0) := by
      funext i; fin_cases i; simp
    simp only [splitInwardNUCA_globalRule_apply, hnotlt, hnoteq, ↓reduceIte, hsum,
      decide_false] at h1
    exact h1
  rw [h0] at h1'
  exact Bool.noConfusion h1'

/-- `splitInwardNUCA.globalRule` is not surjunctive (injective yet non-surjective). -/
theorem not_isSurjunctiveMap_splitInwardNUCA :
    ¬ IsSurjunctiveMap splitInwardNUCA.globalRule :=
  fun h ↦ not_surjective_splitInwardNUCA (h injective_splitInwardNUCA)

end Witnesses

end PaperLib.Dynamics
