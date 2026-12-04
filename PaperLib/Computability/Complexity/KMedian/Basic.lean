module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RazSafra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Canonical Finite Metric $k$-Median Carrier, Encoding, and $\mathrm{NP}$ Membership

Formalizes the canonical finite integer-valued metric $k$-median carrier
(`PaperLib.Computability.KMedianInstance`), its embedding into Mathlib's `MetricSpace`
(`PaperLib.Computability.KMedianInstance.toMetricSpace`), service-distance and total-cost
monotonicity API (`PaperLib.Computability.KMedianInstance.clientDist`,
`PaperLib.Computability.KMedianInstance.totalCost`), unary padded distance-matrix encodings
(`PaperLib.Computability.encodeKMedian`, `PaperLib.Computability.encodeKMedianDecision`),
polynomial-time dimension and distance extractors, and unconditional $\mathrm{NP}$ membership
(`PaperLib.Computability.kMedianLanguage_inNP`) under standard Lean axioms.

## Main declarations

- **Canonical finite metric $k$-median carrier & cost API**:
  `PaperLib.Computability.KMedianInstance`, `PaperLib.Computability.KMedianInstance.clientPt`,
  `PaperLib.Computability.KMedianInstance.facilityPt`,
  `PaperLib.Computability.KMedianInstance.toMetricSpace`,
  `PaperLib.Computability.KMedianInstance.discrete`,
  `PaperLib.Computability.KMedianInstance.clientDist`,
  `PaperLib.Computability.KMedianInstance.clientDist_of_nonempty`,
  `PaperLib.Computability.KMedianInstance.clientDist_le_of_mem`,
  `PaperLib.Computability.KMedianInstance.exists_mem_clientDist_eq`,
  `PaperLib.Computability.KMedianInstance.one_le_clientDist_of_nonempty`,
  `PaperLib.Computability.KMedianInstance.clientDist_antitone`,
  `PaperLib.Computability.KMedianInstance.totalCost`,
  `PaperLib.Computability.KMedianInstance.totalCost_antitone`.
- **Unary padded matrix encoding & polynomial-time extractors**:
  `PaperLib.Computability.KMedianInstance.width`,
  `PaperLib.Computability.KMedianInstance.one_le_width`,
  `PaperLib.Computability.KMedianInstance.dist_lt_width`,
  `PaperLib.Computability.KMedianInstance.distBits`,
  `PaperLib.Computability.KMedianInstance.distBits_getD_entry`,
  `PaperLib.Computability.encodeKMedian`,
  `PaperLib.Computability.encodeKMedian_injective`,
  `PaperLib.Computability.KMedianDecisionInstance`,
  `PaperLib.Computability.encodeKMedianDecision`,
  `PaperLib.Computability.encodeKMedianDecision_injective`,
  `PaperLib.Computability.computableInPolyTime_numClients_kMedian`,
  `PaperLib.Computability.computableInPolyTime_numFacilities_kMedian`,
  `PaperLib.Computability.computableInPolyTime_width_kMedian`,
  `PaperLib.Computability.computableInPolyTime_distBits_kMedian`,
  `PaperLib.Computability.computableInPolyTime_dist_kMedian`.
- **Decision language & $\mathrm{NP}$ membership**:
  `PaperLib.Computability.kMedianLanguage`, `PaperLib.Computability.mem_kMedianLanguage_iff`,
  `PaperLib.Computability.mem_kMedianLanguage_iff_le`,
  `PaperLib.Computability.kMedianLanguage_inNP`.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Canonical Finite Metric $k$-Median Carrier and Cost API -/

/-- Canonical finite integer-valued metric $k$-median instance with `numClients` client
locations and `numFacilities` candidate facility locations on the joint point set
`Fin (numClients + numFacilities)`. -/
@[ext]
structure KMedianInstance where
  /-- Number of clients `n_C`. -/
  numClients : ℕ
  /-- Number of candidate facilities `n_F`. -/
  numFacilities : ℕ
  /-- Integer metric distance on `Fin (numClients + numFacilities)`. -/
  dist : Fin (numClients + numFacilities) → Fin (numClients + numFacilities) → ℕ
  /-- Zero self-distance. -/
  dist_self : ∀ x, dist x x = 0
  /-- Definiteness of zero distance. -/
  dist_eq_zero : ∀ x y, dist x y = 0 → x = y
  /-- Symmetry of the metric. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Triangle inequality. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

namespace KMedianInstance

/-- Embedding of client index `i : Fin I.numClients` into `Fin (I.numClients + I.numFacilities)`. -/
@[expose]
def clientPt (I : KMedianInstance) (i : Fin I.numClients) :
    Fin (I.numClients + I.numFacilities) :=
  Fin.castAdd _ i

lemma clientPt_def (I : KMedianInstance) (i : Fin I.numClients) :
    I.clientPt i = Fin.castAdd _ i := rfl

@[simp, grind =]
lemma clientPt_val (I : KMedianInstance) (i : Fin I.numClients) :
    (I.clientPt i).1 = i.1 := rfl

/-- Embedding of facility index `j : Fin I.numFacilities` into
`Fin (I.numClients + I.numFacilities)`. -/
@[expose]
def facilityPt (I : KMedianInstance) (j : Fin I.numFacilities) :
    Fin (I.numClients + I.numFacilities) :=
  Fin.natAdd _ j

lemma facilityPt_def (I : KMedianInstance) (j : Fin I.numFacilities) :
    I.facilityPt j = Fin.natAdd _ j := rfl

@[simp, grind =]
lemma facilityPt_val (I : KMedianInstance) (j : Fin I.numFacilities) :
    (I.facilityPt j).1 = I.numClients + j.1 := rfl

/-- Clients and facilities occupy disjoint blocks of `Fin (I.numClients + I.numFacilities)`. -/
theorem clientPt_ne_facilityPt (I : KMedianInstance) (i : Fin I.numClients)
    (j : Fin I.numFacilities) : I.clientPt i ≠ I.facilityPt j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [clientPt_val, facilityPt_val] at hval
  omega

/-- Injectivity of `KMedianInstance.clientPt`. -/
theorem clientPt_injective (I : KMedianInstance) : Function.Injective I.clientPt := by
  intro i₁ i₂ h
  exact Fin.ext (by simpa [clientPt_val] using congrArg Fin.val h)

/-- Injectivity of `KMedianInstance.facilityPt`. -/
theorem facilityPt_injective (I : KMedianInstance) : Function.Injective I.facilityPt := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  simp only [facilityPt_val] at hval
  exact Fin.ext (by omega)

/-- Mathlib `MetricSpace` induced on `Fin (I.numClients + I.numFacilities)` by casting the
integer metric `I.dist` to `ℝ`. -/
@[expose, instance_reducible]
def toMetricSpace (I : KMedianInstance) :
    MetricSpace (Fin (I.numClients + I.numFacilities)) where
  dist x y := (I.dist x y : ℝ)
  dist_self x := by simp [I.dist_self]
  dist_comm x y := by simp [I.dist_comm]
  dist_triangle x y z := by exact_mod_cast I.dist_triangle x y z
  eq_of_dist_eq_zero h := I.dist_eq_zero _ _ (by exact_mod_cast h)

/-- Discrete `0`/`1` metric $k$-median instance with `nC` clients and `nF` facilities. -/
@[expose]
def discrete (nC nF : ℕ) : KMedianInstance where
  numClients := nC
  numFacilities := nF
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_eq_zero x y h := by split_ifs at h with heq; exact heq
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · simp [hxz]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · simp [hxz, hxy]

@[simp, grind =]
lemma discrete_numClients (nC nF : ℕ) : (discrete nC nF).numClients = nC := rfl

@[simp, grind =]
lemma discrete_numFacilities (nC nF : ℕ) : (discrete nC nF).numFacilities = nF := rfl

@[simp, grind =]
lemma discrete_dist (nC nF : ℕ) (x y : Fin (nC + nF)) :
    (discrete nC nF).dist x y = if x = y then 0 else 1 := rfl

/-- Distance from client `i` to the nearest open facility in `S` (defaulting to `0` when `S` is
empty). -/
@[expose]
def clientDist (I : KMedianInstance) (S : Finset (Fin I.numFacilities))
    (i : Fin I.numClients) : ℕ :=
  if h : S.Nonempty then
    (S.image fun j ↦ I.dist (I.clientPt i) (I.facilityPt j)).min' (h.image _)
  else 0

lemma clientDist_def (I : KMedianInstance) (S : Finset (Fin I.numFacilities))
    (i : Fin I.numClients) :
    I.clientDist S i =
      if h : S.Nonempty then
        (S.image fun j ↦ I.dist (I.clientPt i) (I.facilityPt j)).min' (h.image _)
      else 0 := rfl

/-- Unfolding `clientDist` when the open facility set `S` is nonempty. -/
theorem clientDist_of_nonempty (I : KMedianInstance) {S : Finset (Fin I.numFacilities)}
    (i : Fin I.numClients) (h : S.Nonempty) :
    I.clientDist S i =
      (S.image fun j ↦ I.dist (I.clientPt i) (I.facilityPt j)).min' (h.image _) := by
  simp [clientDist, h]

/-- Service distance `I.clientDist S i` is bounded above by the distance to any `j ∈ S`. -/
theorem clientDist_le_of_mem (I : KMedianInstance) {S : Finset (Fin I.numFacilities)}
    (i : Fin I.numClients) {j : Fin I.numFacilities} (hj : j ∈ S) :
    I.clientDist S i ≤ I.dist (I.clientPt i) (I.facilityPt j) := by
  have hne : S.Nonempty := ⟨j, hj⟩
  rw [I.clientDist_of_nonempty i hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

/-- Every nonempty open facility set `S` attains `I.clientDist S i` at some `j ∈ S`. -/
theorem exists_mem_clientDist_eq (I : KMedianInstance) {S : Finset (Fin I.numFacilities)}
    (i : Fin I.numClients) (hne : S.Nonempty) :
    ∃ j ∈ S, I.clientDist S i = I.dist (I.clientPt i) (I.facilityPt j) := by
  rw [I.clientDist_of_nonempty i hne]
  let img := S.image fun j ↦ I.dist (I.clientPt i) (I.facilityPt j)
  obtain ⟨j, hj, hmin⟩ := Finset.mem_image.mp (img.min'_mem (hne.image _))
  exact ⟨j, hj, hmin.symm⟩

/-- On any nonempty facility set `S`, every client distance is at least `1`. -/
theorem one_le_clientDist_of_nonempty (I : KMedianInstance) {S : Finset (Fin I.numFacilities)}
    (i : Fin I.numClients) (hne : S.Nonempty) : 1 ≤ I.clientDist S i := by
  obtain ⟨j, _, hEq⟩ := I.exists_mem_clientDist_eq i hne
  rw [hEq]
  by_contra hlt
  exact I.clientPt_ne_facilityPt i j (I.dist_eq_zero _ _ (by omega))

/-- Opening additional facilities does not increase any client's service distance. -/
theorem clientDist_antitone (I : KMedianInstance) {S₁ S₂ : Finset (Fin I.numFacilities)}
    (i : Fin I.numClients) (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty) :
    I.clientDist S₂ i ≤ I.clientDist S₁ i := by
  obtain ⟨j, hj, hEq⟩ := I.exists_mem_clientDist_eq i hne
  rw [hEq]
  exact I.clientDist_le_of_mem i (hsub hj)

/-- Total $k$-median connection cost `∑ i : Fin I.numClients, I.clientDist S i`. -/
@[expose]
def totalCost (I : KMedianInstance) (S : Finset (Fin I.numFacilities)) : ℕ :=
  ∑ i : Fin I.numClients, I.clientDist S i

lemma totalCost_def (I : KMedianInstance) (S : Finset (Fin I.numFacilities)) :
    I.totalCost S = ∑ i : Fin I.numClients, I.clientDist S i := rfl

/-- Total $k$-median connection cost is antitone under enlarging a nonempty facility set. -/
theorem totalCost_antitone (I : KMedianInstance) {S₁ S₂ : Finset (Fin I.numFacilities)}
    (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty) :
    I.totalCost S₂ ≤ I.totalCost S₁ :=
  Finset.sum_le_sum fun i _ ↦ I.clientDist_antitone i hsub hne

/-! ### Section 2: Unary Padded Matrix Encoding and Polynomial-Time Extractors -/

/-- Unary distance-column width `1 + max_{x, y} I.dist x y`, strictly dominating all entries of
`I.dist` and guaranteeing `1 ≤ I.width`. -/
@[expose]
def width (I : KMedianInstance) : ℕ :=
  1 + Finset.univ.sup
    fun p : Fin (I.numClients + I.numFacilities) × Fin (I.numClients + I.numFacilities) ↦
      I.dist p.1 p.2

lemma width_def (I : KMedianInstance) :
    I.width = 1 + Finset.univ.sup
      fun p : Fin (I.numClients + I.numFacilities) × Fin (I.numClients + I.numFacilities) ↦
        I.dist p.1 p.2 := rfl

/-- `I.width` is always at least `1`. -/
theorem one_le_width (I : KMedianInstance) : 1 ≤ I.width := by
  rw [width_def]; omega

/-- Every distance entry `I.dist x y` is strictly less than `I.width`. -/
theorem dist_lt_width (I : KMedianInstance)
    (x y : Fin (I.numClients + I.numFacilities)) : I.dist x y < I.width := by
  have hle : I.dist x y ≤ Finset.univ.sup
      fun p : Fin (I.numClients + I.numFacilities) × Fin (I.numClients + I.numFacilities) ↦
        I.dist p.1 p.2 :=
    Finset.le_sup (f := fun p : Fin (I.numClients + I.numFacilities) ×
      Fin (I.numClients + I.numFacilities) ↦ I.dist p.1 p.2) (Finset.mem_univ (x, y))
  rw [width_def]; omega

/-- Unary-padded row-major distance-matrix bit-string of `I`, storing for each `x`, `y`, and
`r : Fin I.width` the indicator `decide (r.1 < I.dist x y)`. -/
@[expose]
def distBits (I : KMedianInstance) : List Bool :=
  (List.finRange (I.numClients + I.numFacilities)).flatMap fun x ↦
    (List.finRange (I.numClients + I.numFacilities)).flatMap fun y ↦
      (List.finRange I.width).map fun r ↦ decide (r.1 < I.dist x y)

lemma distBits_def (I : KMedianInstance) :
    I.distBits =
      ((List.finRange (I.numClients + I.numFacilities)).flatMap fun x ↦
        (List.finRange (I.numClients + I.numFacilities)).flatMap fun y ↦
          (List.finRange I.width).map fun r ↦ decide (r.1 < I.dist x y)) := rfl

@[simp, grind =]
lemma length_distBits (I : KMedianInstance) :
    I.distBits.length =
      (I.numClients + I.numFacilities) * (I.numClients + I.numFacilities) * I.width := by
  rw [distBits_def, List.length_flatMap]
  simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

end KMedianInstance

private lemma getElem?_flatMap_const_km {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_km hf as k j hj

/-- Indexed bit lookup in `I.distBits`: entry `(x * (nC + nF) + y) * width + r` equals
`decide (r.1 < I.dist x y)`. -/
theorem KMedianInstance.distBits_getD_entry (I : KMedianInstance)
    (x y : Fin (I.numClients + I.numFacilities)) (r : Fin I.width) :
    I.distBits.getD ((x.1 * (I.numClients + I.numFacilities) + y.1) * I.width + r.1) false =
      decide (r.1 < I.dist x y) := by
  let n := I.numClients + I.numFacilities
  let W := I.width
  let row : Fin n → List Bool := fun x' ↦
    (List.finRange n).flatMap fun y' ↦
      (List.finRange W).map fun r' ↦ decide (r'.1 < I.dist x' y')
  have hrow_len : ∀ x' : Fin n, (row x').length = n * W := fun x' ↦ by
    simp [row, List.length_flatMap, List.map_const']
  have hyr_lt : y.1 * W + r.1 < n * W := by
    have hy : y.1 + 1 ≤ n := y.2
    have hr : r.1 < W := r.2
    calc y.1 * W + r.1 < y.1 * W + W := Nat.add_lt_add_left hr _
      _ = (y.1 + 1) * W := by ring
      _ ≤ n * W := Nat.mul_le_mul_right W hy
  have hidx : (x.1 * n + y.1) * W + r.1 = x.1 * (n * W) + (y.1 * W + r.1) := by ring
  rw [List.getD_eq_getElem?_getD, hidx, KMedianInstance.distBits_def]
  change ((List.finRange n).flatMap row)[x.1 * (n * W) + (y.1 * W + r.1)]?.getD false = _
  rw [getElem?_flatMap_const_km hrow_len _ x.1 (y.1 * W + r.1) hyr_lt,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact x.2)]
  simp only [List.getElem_finRange, Option.bind_some]
  dsimp only [row]
  rw [getElem?_flatMap_const_km (m := W) (fun _ ↦ by simp) _ y.1 r.1 r.2,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact y.2)]
  simp only [List.getElem_finRange, Option.bind_some]
  rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_finRange]; exact r.2)]
  simp

/-- Canonical finite-alphabet encoding of `I : KMedianInstance`, pairing `(I.numClients,
I.numFacilities)` in unary with `(I.width, I.distBits)`. -/
@[expose]
def encodeKMedian (I : KMedianInstance) : List ((Unit ⊕ Unit) ⊕ (Unit ⊕ Bool)) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit)
    (encodeProdList unaryUnit (id : List Bool → List Bool))
    ((I.numClients, I.numFacilities), (I.width, I.distBits))

lemma encodeKMedian_def (I : KMedianInstance) :
    encodeKMedian I =
      encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList unaryUnit (id : List Bool → List Bool))
        ((I.numClients, I.numFacilities), (I.width, I.distBits)) := rfl

@[simp, grind =]
lemma length_encodeKMedian (I : KMedianInstance) :
    (encodeKMedian I).length =
      I.numClients + I.numFacilities + I.width +
        (I.numClients + I.numFacilities) * (I.numClients + I.numFacilities) * I.width := by
  simp only [encodeKMedian_def, length_encodeProdList, length_unaryUnit, id_eq,
    KMedianInstance.length_distBits]
  omega

private lemma prodList_injective_km {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hb : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (hea ha) (heb hb)

private lemma unaryUnit_injective_km : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [unaryUnit_def] using congrArg List.length h

private lemma unaryProd_injective_km :
    Function.Injective (encodeProdList unaryUnit unaryUnit) :=
  prodList_injective_km unaryUnit_injective_km unaryUnit_injective_km

/-- `encodeKMedian` is injective on `KMedianInstance`. -/
theorem encodeKMedian_injective : Function.Injective encodeKMedian := by
  intro I₁ I₂ h
  have hpair := prodList_injective_km unaryProd_injective_km
    (prodList_injective_km unaryUnit_injective_km Function.injective_id) h
  injection hpair with hdims hmat
  injection hdims with hc hf
  injection hmat with hw hbits
  have hdist_eq : ∀ (nC nF : ℕ) (d₁ d₂ : Fin (nC + nF) → Fin (nC + nF) → ℕ)
      hs₁ he₁ hc₁ ht₁ hs₂ he₂ hc₂ ht₂,
      let I₁' : KMedianInstance := ⟨nC, nF, d₁, hs₁, he₁, hc₁, ht₁⟩
      let I₂' : KMedianInstance := ⟨nC, nF, d₂, hs₂, he₂, hc₂, ht₂⟩
      I₁'.width = I₂'.width → I₁'.distBits = I₂'.distBits → d₁ = d₂ := by
    intro nC nF d₁ d₂ hs₁ he₁ hc₁ ht₁ hs₂ he₂ hc₂ ht₂ I₁' I₂' hw' hbits'
    funext x y
    have hlt₁ : d₁ x y < I₁'.width := I₁'.dist_lt_width x y
    have hlt₂ : d₂ x y < I₂'.width := I₂'.dist_lt_width x y
    have hent : ∀ r (hr₁ : r < I₁'.width) (hr₂ : r < I₂'.width),
        decide (r < d₁ x y) = decide (r < d₂ x y) := fun r hr₁ hr₂ ↦ by
      have he₁' : I₁'.distBits.getD ((x.1 * (nC + nF) + y.1) * I₁'.width + r) false =
          decide (r < d₁ x y) := I₁'.distBits_getD_entry x y ⟨r, hr₁⟩
      have he₂' : I₂'.distBits.getD ((x.1 * (nC + nF) + y.1) * I₂'.width + r) false =
          decide (r < d₂ x y) := I₂'.distBits_getD_entry x y ⟨r, hr₂⟩
      rw [hw', hbits'] at he₁'
      exact he₁'.symm.trans he₂'
    have hle₁ : d₂ x y ≤ d₁ x y := by
      have h1 := hent (d₁ x y) hlt₁ (hw' ▸ hlt₁)
      have hnot : ¬ (d₁ x y < d₂ x y) := fun hlt ↦ by simp [hlt] at h1
      omega
    have hle₂ : d₁ x y ≤ d₂ x y := by
      have h2 := hent (d₂ x y) (hw' ▸ hlt₂) hlt₂
      have hnot : ¬ (d₂ x y < d₁ x y) := fun hlt ↦ by simp [hlt] at h2
      omega
    exact le_antisymm hle₂ hle₁
  cases I₁ with | mk nC₁ nF₁ d₁ hs₁ he₁ hc₁ ht₁ =>
  cases I₂ with | mk nC₂ nF₂ d₂ hs₂ he₂ hc₂ ht₂ =>
  dsimp only at hc hf hw hbits
  subst hc; subst hf
  exact KMedianInstance.ext rfl rfl
    (heq_of_eq (hdist_eq nC₁ nF₁ d₁ d₂ hs₁ he₁ hc₁ ht₁ hs₂ he₂ hc₂ ht₂ hw hbits))

/-- Canonical carrier for the $k$-median decision problem: `((I, k), t)` with facility budget
`k : ℕ` and total cost threshold `t : ℕ`. -/
abbrev KMedianDecisionInstance : Type := (KMedianInstance × ℕ) × ℕ

/-- Canonical encoding of `((I, k), t) : KMedianDecisionInstance`. -/
@[expose]
def encodeKMedianDecision (q : KMedianDecisionInstance) :
    List ((((Unit ⊕ Unit) ⊕ (Unit ⊕ Bool)) ⊕ Unit) ⊕ Unit) :=
  encodeProdList (encodeProdList encodeKMedian unaryUnit) unaryUnit q

lemma encodeKMedianDecision_def (q : KMedianDecisionInstance) :
    encodeKMedianDecision q =
      encodeProdList (encodeProdList encodeKMedian unaryUnit) unaryUnit q := rfl

@[simp, grind =]
lemma length_encodeKMedianDecision (q : KMedianDecisionInstance) :
    (encodeKMedianDecision q).length = (encodeKMedian q.1.1).length + q.1.2 + q.2 := by
  simp only [encodeKMedianDecision_def, length_encodeProdList, length_unaryUnit]

/-- `encodeKMedianDecision` is injective on `KMedianDecisionInstance`. -/
theorem encodeKMedianDecision_injective : Function.Injective encodeKMedianDecision :=
  prodList_injective_km
    (prodList_injective_km encodeKMedian_injective unaryUnit_injective_km)
    unaryUnit_injective_km

section PolyExtractors

private lemma rawPair_kMedian :
    ComputableInPolyTime encodeKMedian
      (encodeProdList (encodeProdList unaryUnit unaryUnit)
        (encodeProdList unaryUnit (id : List Bool → List Bool)))
      (fun I : KMedianInstance ↦ ((I.numClients, I.numFacilities), (I.width, I.distBits))) :=
  (computableInPolyTime_id
    (id : List ((Unit ⊕ Unit) ⊕ (Unit ⊕ Bool)) →
      List ((Unit ⊕ Unit) ⊕ (Unit ⊕ Bool)))).reencode fun _ ↦ rfl

/-- Extracting `I.numClients` in unary from `encodeKMedian I` is computable in polynomial
time. -/
theorem computableInPolyTime_numClients_kMedian :
    ComputableInPolyTime encodeKMedian unaryUnit KMedianInstance.numClients :=
  (rawPair_kMedian.comp
    (computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit)
      (encodeProdList unaryUnit (id : List Bool → List Bool)))).comp
    (computableInPolyTime_fst unaryUnit unaryUnit)

/-- Extracting `I.numFacilities` in unary from `encodeKMedian I` is computable in polynomial
time. -/
theorem computableInPolyTime_numFacilities_kMedian :
    ComputableInPolyTime encodeKMedian unaryUnit KMedianInstance.numFacilities :=
  (rawPair_kMedian.comp
    (computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit)
      (encodeProdList unaryUnit (id : List Bool → List Bool)))).comp
    (computableInPolyTime_snd unaryUnit unaryUnit)

/-- Extracting `I.width` in unary from `encodeKMedian I` is computable in polynomial time. -/
theorem computableInPolyTime_width_kMedian :
    ComputableInPolyTime encodeKMedian unaryUnit KMedianInstance.width :=
  (rawPair_kMedian.comp
    (computableInPolyTime_snd (encodeProdList unaryUnit unaryUnit)
      (encodeProdList unaryUnit (id : List Bool → List Bool)))).comp
    (computableInPolyTime_fst unaryUnit (id : List Bool → List Bool))

/-- Extracting `I.distBits` from `encodeKMedian I` is computable in polynomial time. -/
theorem computableInPolyTime_distBits_kMedian :
    ComputableInPolyTime encodeKMedian (id : List Bool → List Bool) KMedianInstance.distBits :=
  (rawPair_kMedian.comp
    (computableInPolyTime_snd (encodeProdList unaryUnit unaryUnit)
      (encodeProdList unaryUnit (id : List Bool → List Bool)))).comp
    (computableInPolyTime_snd unaryUnit (id : List Bool → List Bool))

private lemma count_range_lt_eq_km (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Extracting `I.dist x y` in unary for `((I, x), y)` (returning `0` when `x` or `y` is out of
bounds) is computable in polynomial time via `count_lt` on `I.distBits`. -/
theorem computableInPolyTime_dist_kMedian :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeKMedian unaryUnit) unaryUnit)
      unaryUnit
      (fun q : (KMedianInstance × ℕ) × ℕ ↦
        if hx : q.1.2 < q.1.1.numClients + q.1.1.numFacilities then
          if hy : q.2 < q.1.1.numClients + q.1.1.numFacilities then
            q.1.1.dist ⟨q.1.2, hx⟩ ⟨q.2, hy⟩
          else 0
        else 0) := by
  let enc1 := encodeProdList encodeKMedian unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hI2 : ComputableInPolyTime enc2 encodeKMedian
      (fun q : (KMedianInstance × ℕ) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeKMedian unaryUnit)
  have hx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (KMedianInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeKMedian unaryUnit)
  have hy2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (KMedianInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hW2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (KMedianInstance × ℕ) × ℕ ↦ q.1.1.width) :=
    hI2.comp computableInPolyTime_width_kMedian
  have hq3 : ComputableInPolyTime enc3 enc2 (fun u : ((KMedianInstance × ℕ) × ℕ) × ℕ ↦ u.1) :=
    computableInPolyTime_fst enc2 unaryUnit
  have hr3 : ComputableInPolyTime enc3 unaryUnit (fun u : ((KMedianInstance × ℕ) × ℕ) × ℕ ↦ u.2) :=
    computableInPolyTime_snd enc2 unaryUnit
  have hI3 := hq3.comp hI2
  have hx3 := hq3.comp hx2
  have hy3 := hq3.comp hy2
  have hn3 := ((hI3.comp computableInPolyTime_numClients_kMedian).prodMk
    (hI3.comp computableInPolyTime_numFacilities_kMedian)).comp computableInPolyTime_add_unary
  have hW3 := hI3.comp computableInPolyTime_width_kMedian
  have hbits3 := hI3.comp computableInPolyTime_distBits_kMedian
  have hxlt := (hx3.prodMk hn3).comp computableInPolyTime_lt_unary
  have hylt := (hy3.prodMk hn3).comp computableInPolyTime_lt_unary
  have hidx :=
    ((((((hx3.prodMk hn3).comp computableInPolyTime_mul_unary).prodMk hy3).comp
      computableInPolyTime_add_unary).prodMk hW3).comp
        computableInPolyTime_mul_unary).prodMk hr3 |>.comp computableInPolyTime_add_unary
  have hbit := (hbits3.prodMk hidx).comp computableInPolyTime_list_getD
  let predFn : ((KMedianInstance × ℕ) × ℕ) × ℕ → Bool := fun u ↦
    let I := u.1.1.1
    let x := u.1.1.2
    let y := u.1.2
    decide (x < I.numClients + I.numFacilities) &&
      (decide (y < I.numClients + I.numFacilities) &&
        I.distBits.getD ((x * (I.numClients + I.numFacilities) + y) * I.width + u.2) false)
  have hpred : ComputableInPolyTime enc3 encodeBool predFn :=
    (hxlt.and (hylt.and hbit)).of_eq fun _ ↦ rfl
  refine (hW2.count_lt hpred).of_eq fun ⟨⟨I, x⟩, y⟩ ↦ ?_
  dsimp only [predFn]
  by_cases hx : x < I.numClients + I.numFacilities
  · by_cases hy : y < I.numClients + I.numFacilities
    · split_ifs
      have hflt : (List.range I.width).filter (fun r ↦
          decide (x < I.numClients + I.numFacilities) &&
            (decide (y < I.numClients + I.numFacilities) &&
              I.distBits.getD ((x * (I.numClients + I.numFacilities) + y) * I.width + r) false)) =
          (List.range I.width).filter (fun r ↦ decide (r < I.dist ⟨x, hx⟩ ⟨y, hy⟩)) := by
        refine List.filter_congr fun r hr ↦ ?_
        simp only [hx, hy, decide_true, Bool.true_and]
        exact I.distBits_getD_entry ⟨x, hx⟩ ⟨y, hy⟩ ⟨r, List.mem_range.mp hr⟩
      rw [hflt]
      exact count_range_lt_eq_km I.width (I.dist ⟨x, hx⟩ ⟨y, hy⟩) (I.dist_lt_width _ _).le
    · split_ifs
      rw [List.filter_eq_nil_iff.mpr fun r _ ↦ by simp [hy], List.length_nil]
  · split_ifs
    rw [List.filter_eq_nil_iff.mpr fun r _ ↦ by simp [hx], List.length_nil]

end PolyExtractors

/-! ### Section 3: Decision Language and $\mathrm{NP}$ Membership -/

/-- Canonical finite metric $k$-median decision language: triples `((I, k), t)` admitting a
nonempty facility subset `S` of exact cardinality `k` with `I.totalCost S ≤ t`. -/
@[expose]
def kMedianLanguage : Set KMedianDecisionInstance :=
  {q | ∃ S : Finset (Fin q.1.1.numFacilities),
    S.Nonempty ∧ S.card = q.1.2 ∧ q.1.1.totalCost S ≤ q.2}

lemma kMedianLanguage_def :
    kMedianLanguage =
      {q : KMedianDecisionInstance |
        ∃ S : Finset (Fin q.1.1.numFacilities),
          S.Nonempty ∧ S.card = q.1.2 ∧ q.1.1.totalCost S ≤ q.2} := rfl

@[grind =]
lemma mem_kMedianLanguage_iff {q : KMedianDecisionInstance} :
    q ∈ kMedianLanguage ↔
      ∃ S : Finset (Fin q.1.1.numFacilities),
        S.Nonempty ∧ S.card = q.1.2 ∧ q.1.1.totalCost S ≤ q.2 := Iff.rfl

private lemma exists_superset_card_eq_km {α : Type*} {S T : Finset α} {k : ℕ}
    (hsub : S ⊆ T) (hlo : S.card ≤ k) (hhi : k ≤ T.card) :
    ∃ S', S ⊆ S' ∧ S' ⊆ T ∧ S'.card = k := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlo
  induction m generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hsub, by omega⟩
  | succ m ih =>
    have hlt : S.card < T.card := by omega
    have hne : (T \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hsub]; omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.mp hx
    have hcard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
    obtain ⟨S', hS', hT', hcard'⟩ :=
      ih (Finset.insert_subset_iff.mpr ⟨hxT, hsub⟩) (by omega) (by omega)
    exact ⟨S', (Finset.subset_insert x S).trans hS', hT', hcard'⟩

/-- For `1 ≤ k` and `k ≤ I.numFacilities`, requiring exact cardinality `S.card = k` is
equivalent to requiring `S.card ≤ k` (by adding arbitrary unused facilities via monotonicity of
`totalCost`). -/
theorem mem_kMedianLanguage_iff_le {I : KMedianInstance} {k t : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ I.numFacilities) :
    ((I, k), t) ∈ kMedianLanguage ↔
      ∃ S : Finset (Fin I.numFacilities), S.Nonempty ∧ S.card ≤ k ∧ I.totalCost S ≤ t := by
  rw [mem_kMedianLanguage_iff]
  constructor
  · rintro ⟨S, hne, hcard, hcost⟩; exact ⟨S, hne, hcard.le, hcost⟩
  · rintro ⟨S, hne, hcard, hcost⟩
    have hhi : k ≤ (Finset.univ : Finset (Fin I.numFacilities)).card := by simpa using hkm
    obtain ⟨S', hsub, _, hcard'⟩ := exists_superset_card_eq_km (Finset.subset_univ S) hcard hhi
    exact ⟨S', Finset.card_pos.mp (hcard' ▸ hk1), hcard',
      (I.totalCost_antitone hsub hne).trans hcost⟩

private lemma count_range_finset_filter_km (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.2]

private lemma sum_range_fin_eq_km {f : ℕ → ℕ} (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ∑ i : Fin n, f i.1 := by
  simpa using (Fin.sum_univ_eq_sum_range f n).symm

/-- `kMedianLanguage` belongs to `InNP encodeKMedianDecision`. -/
theorem kMedianLanguage_inNP : InNP encodeKMedianDecision kMedianLanguage := by
  let enc0 := encodeKMedianDecision
  let enc := encodeProdList enc0 (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  let encIJS := encodeProdList encIJ (id : List Bool → List Bool)
  have hq : ComputableInPolyTime enc enc0 Prod.fst :=
    computableInPolyTime_fst enc0 (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd enc0 (id : List Bool → List Bool)
  have hI : ComputableInPolyTime enc encodeKMedian (fun p ↦ p.1.1.1) :=
    hq.comp ((computableInPolyTime_fst (encodeProdList encodeKMedian unaryUnit) unaryUnit).comp
      (computableInPolyTime_fst encodeKMedian unaryUnit))
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.2) :=
    hq.comp ((computableInPolyTime_fst (encodeProdList encodeKMedian unaryUnit) unaryUnit).comp
      (computableInPolyTime_snd encodeKMedian unaryUnit))
  have ht : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    hq.comp (computableInPolyTime_snd (encodeProdList encodeKMedian unaryUnit) unaryUnit)
  have hnC : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.numClients) :=
    hI.comp computableInPolyTime_numClients_kMedian
  have hnF : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.numFacilities) :=
    hI.comp computableInPolyTime_numFacilities_kMedian
  have chkOneLeK :=
    ((computableInPolyTime_const enc unaryUnit 1).prodMk hk).comp computableInPolyTime_le_unary
  have hwJ : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun r : (KMedianDecisionInstance × List Bool) × ℕ ↦ r.1.2.getD r.2 false) :=
    (((computableInPolyTime_fst enc unaryUnit).comp hw).prodMk
      (computableInPolyTime_snd enc unaryUnit)).comp computableInPolyTime_list_getD
  have hcnt := hnF.count_lt hwJ
  have chkCard := (hcnt.prodMk hk).comp computableInPolyTime_eq_unary
  let distRaw : ((KMedianDecisionInstance × List Bool) × ℕ) × ℕ → ℕ :=
    fun u ↦
      let I := u.1.1.1.1.1
      let i := u.1.2
      let j := u.2
      if hx : i < I.numClients + I.numFacilities then
        if hy : I.numClients + j < I.numClients + I.numFacilities then
          I.dist ⟨i, hx⟩ ⟨I.numClients + j, hy⟩
        else 0
      else 0
  let step : (((KMedianDecisionInstance × List Bool) × ℕ) × ℕ) × List Bool → List Bool :=
    fun u ↦
      if u.1.1.1.2.getD u.1.2 false then
        if decide (u.2.length ≤ distRaw u.1) then u.2 else List.replicate (distRaw u.1) true
      else u.2
  let init : (KMedianDecisionInstance × List Bool) × ℕ → List Bool :=
    fun r ↦ List.replicate r.1.1.1.1.width true
  have hp_IJS : ComputableInPolyTime encIJS enc (fun u ↦ u.1.1.1) :=
    ((computableInPolyTime_fst encIJ (id : List Bool → List Bool)).comp
      (computableInPolyTime_fst encI unaryUnit)).comp (computableInPolyTime_fst enc unaryUnit)
  have hI_IJS := hp_IJS.comp hI
  have hw_IJS := hp_IJS.comp hw
  have hi_IJS : ComputableInPolyTime encIJS unaryUnit (fun u ↦ u.1.1.2) :=
    (computableInPolyTime_fst encIJ (id : List Bool → List Bool)).comp
      ((computableInPolyTime_fst encI unaryUnit).comp (computableInPolyTime_snd enc unaryUnit))
  have hj_IJS : ComputableInPolyTime encIJS unaryUnit (fun u ↦ u.1.2) :=
    (computableInPolyTime_fst encIJ (id : List Bool → List Bool)).comp
      (computableInPolyTime_snd encI unaryUnit)
  have hst_IJS : ComputableInPolyTime encIJS (id : List Bool → List Bool) (fun u ↦ u.2) :=
    computableInPolyTime_snd encIJ (id : List Bool → List Bool)
  have hfac_IJS :=
    ((hI_IJS.comp computableInPolyTime_numClients_kMedian).prodMk hj_IJS).comp
      computableInPolyTime_add_unary
  have hd_IJS : ComputableInPolyTime encIJS unaryUnit (fun u ↦ distRaw u.1) :=
    ((hI_IJS.prodMk hi_IJS).prodMk hfac_IJS).comp computableInPolyTime_dist_kMedian
  have hacc_IJS := hst_IJS.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hrep_IJS :=
    (hd_IJS.prodMk (computableInPolyTime_const encIJS encodeBool true)).comp
      computableInPolyTime_list_replicate
  have hmin_IJS := ComputableInPolyTime.ite
    ((hacc_IJS.prodMk hd_IJS).comp computableInPolyTime_le_unary) hst_IJS hrep_IJS
  have hsel_IJS := (hw_IJS.prodMk hj_IJS).comp computableInPolyTime_list_getD
  have hstep : ComputableInPolyTime encIJS (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite hsel_IJS hmin_IJS hst_IJS).of_eq fun _ ↦ rfl
  have hbound_I : ComputableInPolyTime encI unaryUnit (fun r ↦ r.1.1.1.1.numFacilities) :=
    (computableInPolyTime_fst enc unaryUnit).comp hnF
  have hinit_I : ComputableInPolyTime encI (id : List Bool → List Bool) init :=
    (((computableInPolyTime_fst enc unaryUnit).comp hI).comp computableInPolyTime_width_kMedian
      |>.prodMk (computableInPolyTime_const encI encodeBool true)).comp
      computableInPolyTime_list_replicate
  have hstep_len_le : ∀ r m, (iterUnary step init r m).length ≤ r.1.1.1.1.width := fun r m ↦ by
    induction m with
    | zero => simp [init]
    | succ m ih =>
      rw [iterUnary_succ]; dsimp only [step] at *
      split_ifs with h1 h2
      · exact ih
      · simp only [List.length_replicate, decide_eq_true_eq] at *; omega
      · exact ih
  have hiter_I := hbound_I.iterate_unary hinit_I hstep Polynomial.X fun r m _ ↦ by
    refine (hstep_len_le r m).trans ?_
    simp only [encI, enc, enc0, Polynomial.eval_X, length_encodeProdList,
      length_encodeKMedianDecision, length_encodeKMedian]
    omega
  have hclient_val : ComputableInPolyTime encI unaryUnit
      (fun r ↦ (iterUnary step init r r.1.1.1.1.numFacilities).length) :=
    hiter_I.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have chkCost := ((ComputableInPolyTime.sum_lt_unary hnC hclient_val).prodMk ht).comp
    computableInPolyTime_le_unary
  have hiter_spec : ∀ (I : KMedianInstance) (k t : ℕ) (w : List Bool) (i : ℕ)
      (hi : i < I.numClients) (m : ℕ), m ≤ I.numFacilities →
      let r : (KMedianDecisionInstance × List Bool) × ℕ := ((((I, k), t), w), i)
      let len := (iterUnary step init r m).length
      len ≤ I.width ∧
        (∀ j < m, w.getD j false = true → (hj : j < I.numFacilities) →
          len ≤ I.dist (I.clientPt ⟨i, hi⟩) (I.facilityPt ⟨j, hj⟩)) ∧
        ((¬ ∃ j < m, w.getD j false = true) → len = I.width) ∧
        ((∃ j < m, w.getD j false = true) →
          ∃ j < m, ∃ hj : j < I.numFacilities, w.getD j false = true ∧
            len = I.dist (I.clientPt ⟨i, hi⟩) (I.facilityPt ⟨j, hj⟩)) := by
    intro I k t w i hi m hm
    dsimp only
    induction m with
    | zero =>
      refine ⟨by simp [init], fun j hj ↦ (Nat.not_lt_zero j hj).elim,
        fun _ ↦ by simp [init], ?_⟩
      rintro ⟨j, hj, _⟩; exact (Nat.not_lt_zero j hj).elim
    | succ m ih =>
      obtain ⟨ih_le, ih_mem, ih_none, ih_some⟩ := ih (by omega)
      have hstep_outer :
          iterUnary step init ((((I, k), t), w), i) (m + 1) =
            if w.getD m false = true then
              if decide ((iterUnary step init ((((I, k), t), w), i) m).length ≤
                  distRaw (((((I, k), t), w), i), m)) then
                iterUnary step init ((((I, k), t), w), i) m
              else List.replicate (distRaw (((((I, k), t), w), i), m)) true
            else iterUnary step init ((((I, k), t), w), i) m :=
        iterUnary_succ step init ((((I, k), t), w), i) m
      rw [hstep_outer]
      by_cases hwm : w.getD m false = true
      · simp only [hwm, ↓reduceIte]
        have hx' : i < I.numClients + I.numFacilities := by omega
        have hy' : I.numClients + m < I.numClients + I.numFacilities := by omega
        have hd_eq : distRaw (((((I, k), t), w), i), m) =
            I.dist (I.clientPt ⟨i, hi⟩) (I.facilityPt ⟨m, hm⟩) := by
          dsimp only [distRaw]
          simp only [hx', hy', ↓reduceDIte]
          congr 1
        have hd_lt : distRaw (((((I, k), t), w), i), m) < I.width := by
          rw [hd_eq]; exact I.dist_lt_width _ _
        split_ifs with hle
        · simp only [decide_eq_true_eq] at hle
          have hle' : (iterUnary step init ((((I, k), t), w), i) m).length ≤
              I.dist (I.clientPt ⟨i, hi⟩) (I.facilityPt ⟨m, hm⟩) := by rwa [← hd_eq]
          refine ⟨ih_le, fun j hj hwmj hjf ↦ ?_, fun hno ↦ ?_, fun _ ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
            · exact ih_mem j hjm hwmj hjf
            · exact hle'
          · exact False.elim (hno ⟨m, Nat.lt_succ_self m, hwm⟩)
          · have hex : ∃ j < m, w.getD j false = true := by
              by_contra hno
              have heqW := ih_none hno
              omega
            obtain ⟨j, hjm, hjf, hwj, heqd⟩ := ih_some hex
            exact ⟨j, Nat.lt_succ_of_lt hjm, hjf, hwj, heqd⟩
        · simp only [List.length_replicate, decide_eq_true_eq] at hle ⊢
          have hgt : I.dist (I.clientPt ⟨i, hi⟩) (I.facilityPt ⟨m, hm⟩) <
              (iterUnary step init ((((I, k), t), w), i) m).length := by
            rw [← hd_eq]; omega
          refine ⟨hd_lt.le, fun j hj hwmj hjf ↦ ?_, fun hno ↦ ?_, fun _ ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
            · rw [hd_eq]; exact le_trans hgt.le (ih_mem j hjm hwmj hjf)
            · rw [hd_eq]
          · exact False.elim (hno ⟨m, Nat.lt_succ_self m, hwm⟩)
          · exact ⟨m, Nat.lt_succ_self m, hm, hwm, hd_eq⟩
      · have hwm_f : w.getD m false = false := Bool.eq_false_iff.mpr hwm
        simp only [hwm_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih_le, fun j hj hwmj hjf ↦ ?_, fun hno ↦ ?_, fun hex ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
          · exact ih_mem j hjm hwmj hjf
          · exact False.elim (hwm hwmj)
        · exact ih_none fun ⟨j, hjm, hwj⟩ ↦ hno ⟨j, Nat.lt_succ_of_lt hjm, hwj⟩
        · obtain ⟨j, hj, hwj⟩ := hex
          have hjm : j < m := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
            · exact hjm
            · exact False.elim (hwm hwj)
          obtain ⟨j', hj', hjf, hwj', heqd⟩ := ih_some ⟨j, hjm, hwj⟩
          exact ⟨j', Nat.lt_succ_of_lt hj', hjf, hwj', heqd⟩
  have hclient_eq : ∀ (I : KMedianInstance) (k t : ℕ) (w : List Bool)
      (S : Finset (Fin I.numFacilities))
      (hS_eq : ∀ j : Fin I.numFacilities, j ∈ S ↔ w.getD j.1 false = true)
      (hSne : S.Nonempty) (i : ℕ) (hi : i < I.numClients),
      (iterUnary step init ((((I, k), t), w), i) I.numFacilities).length =
        I.clientDist S ⟨i, hi⟩ := by
    intro I k t w S hS_eq hSne i hi
    obtain ⟨_, hmem, _, hsome⟩ := hiter_spec I k t w i hi I.numFacilities le_rfl
    have ⟨j₀, hj₀S⟩ := hSne
    have hex : ∃ j < I.numFacilities, w.getD j false = true :=
      ⟨j₀.1, j₀.2, (hS_eq j₀).mp hj₀S⟩
    obtain ⟨j₁, _, hj₁f, hwj₁, heq₁⟩ := hsome hex
    refine le_antisymm ?_ ?_
    · obtain ⟨j₂, hj₂S, hc₂⟩ := I.exists_mem_clientDist_eq ⟨i, hi⟩ hSne
      rw [hc₂]; exact hmem j₂.1 j₂.2 ((hS_eq j₂).mp hj₂S) j₂.2
    · rw [heq₁]; exact I.clientDist_le_of_mem ⟨i, hi⟩ ((hS_eq ⟨j₁, hj₁f⟩).mpr hwj₁)
  refine inNP_iff.mpr ⟨Polynomial.X, _, chkOneLeK.and (chkCard.and chkCost), fun q ↦ ?_⟩
  rcases q with ⟨⟨I, k⟩, t⟩
  simp only [mem_kMedianLanguage_iff, Polynomial.eval_X, Function.comp_apply, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨S, hSne, hScard, hcost⟩
    let w : List Bool := (List.finRange I.numFacilities).map fun j ↦ decide (j ∈ S)
    have hw_len : w.length ≤ (encodeKMedianDecision ((I, k), t)).length := by
      rw [length_encodeKMedianDecision, length_encodeKMedian]
      simp only [w, List.length_map, List.length_finRange]; omega
    have hk1 : 1 ≤ k := hScard ▸ Finset.card_pos.mpr hSne
    have hS_eq : ∀ j : Fin I.numFacilities, j ∈ S ↔ w.getD j.1 false = true := fun j ↦ by
      simp [w, List.getD_eq_getElem?_getD, j.2]
    have hcnt_eq :
        ((List.range I.numFacilities).filter (fun j ↦ w.getD j false)).length = k := by
      have hflt : (List.range I.numFacilities).filter (fun j ↦ w.getD j false) =
          (List.range I.numFacilities).filter
            (fun j ↦ if h : j < I.numFacilities then decide (⟨j, h⟩ ∈ S) else false) :=
        List.filter_congr fun j hj ↦ by
          simp [w, List.getD_eq_getElem?_getD, List.mem_range.mp hj]
      rw [hflt, count_range_finset_filter_km I.numFacilities (fun x ↦ decide (x ∈ S))]
      simpa using hScard
    have hsum_eq :
        ∑ i ∈ Finset.range I.numClients,
          (iterUnary step init ((((I, k), t), w), i) I.numFacilities).length =
          I.totalCost S := by
      rw [KMedianInstance.totalCost_def, sum_range_fin_eq_km]
      exact Finset.sum_congr rfl fun i _ ↦
        hclient_eq I k t w S hS_eq hSne i.1 i.2
    exact ⟨w, hw_len, hk1, hcnt_eq, hsum_eq ▸ hcost⟩
  · rintro ⟨w, _, hk1, hcnt_eq, hsum_le⟩
    let S : Finset (Fin I.numFacilities) :=
      Finset.univ.filter fun j ↦ w.getD j.1 false = true
    have hS_eq : ∀ j : Fin I.numFacilities, j ∈ S ↔ w.getD j.1 false = true := fun j ↦ by simp [S]
    have hS_card : S.card = k := by
      have hflt : (List.range I.numFacilities).filter (fun j ↦ w.getD j false) =
          (List.range I.numFacilities).filter
            (fun j ↦ if h : j < I.numFacilities then w.getD (⟨j, h⟩ : Fin I.numFacilities).1 false
              else false) :=
        List.filter_congr fun j hj ↦ by simp [List.mem_range.mp hj]
      rw [hflt, count_range_finset_filter_km I.numFacilities (fun x ↦ w.getD x.1 false)] at hcnt_eq
      exact hcnt_eq
    have hSne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hk1)
    have hsum_eq :
        ∑ i ∈ Finset.range I.numClients,
          (iterUnary step init ((((I, k), t), w), i) I.numFacilities).length =
          I.totalCost S := by
      rw [KMedianInstance.totalCost_def, sum_range_fin_eq_km]
      exact Finset.sum_congr rfl fun i _ ↦
        hclient_eq I k t w S hS_eq hSne i.1 i.2
    exact ⟨S, hSne, hS_card, hsum_eq ▸ hsum_le⟩

end PaperLib.Computability
