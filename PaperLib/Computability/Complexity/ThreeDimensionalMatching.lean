module
public import PaperLib.Computability.Complexity.ThreeSAT
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
/-!
# Canonical Three-Dimensional Matching, $\mathrm{NP}$ Membership, and $\mathrm{NP}$-Completeness
Formalizes balanced Three-Dimensional Matching (`ThreeDMInstance`, `threeDMLanguage`), its
$p^3$-bit tensor-plus-unary encoding (`encodeThreeDM`), bijective coordinate characterization
(`hasPerfectMatching_iff_exists_bijective`), `threeDMLanguage_inNP`, the Garey–Johnson reduction
`threeSATToThreeDM` from 3-SAT, and unconditional $\mathrm{NP}$-completeness
(`threeDMLanguage_isNPComplete`, `inP_threeDMLanguage_iff_eq`) under standard Lean axioms.

## Main declarations
- **Carrier & witnesses**: `ThreeDMInstance`, `IsMatching`, `IsPerfectMatching`,
  `HasPerfectMatching`, `hasPerfectMatching_iff_exists_bijective`, `threeDMLanguage`,
  `zero_partSize_mem_threeDMLanguage`, `not_mem_threeDMLanguage_of_card_edges_lt`,
  `yesWitnessThreeDM`, `noWitnessThreeDM`, `exists_mem_and_not_mem_threeDMLanguage`.
- **Encoding & $\mathrm{NP}$**: `encodeThreeDMTensor`, `encodeThreeDM`, `encodeThreeDM_injective`,
  `computableInPolyTime_partSize_threeDM`, `computableInPolyTime_tensor_threeDM`, `hasEdgeNat`,
  `computableInPolyTime_hasEdgeNat`, `threeDMLanguage_inNP`.
- **Reduction & $\mathrm{NP}$-completeness**: `threeSATToThreeDMEdge`, `threeSATToThreeDM`,
  `threeSATToThreeDM_mem_iff`, `computableInPolyTime_threeSATToThreeDM`,
  `polyTimeManyOneReducible_threeSAT_threeDM`, `threeDMLanguage_isNPHard`,
  `threeDMLanguage_isNPComplete`, `inP_threeDMLanguage_iff_eq`,
  `threeSATToThreeDM_satWitness_mem`, `threeSATToThreeDM_unsatWitness_not_mem`.
-/

@[expose] public section
namespace Computability
/-! ### Section 1: Carrier, Matching Semantics, Bijective Characterization, and Witnesses -/
/-- Canonical instance of balanced Three-Dimensional Matching (3DM). -/
structure ThreeDMInstance where
  /-- Common cardinality of each of the three vertex parts. -/
  partSize : ℕ
  /-- Finite set of ternary hyperedges in `Fin partSize × Fin partSize × Fin partSize`. -/
  edges : Finset (Fin partSize × Fin partSize × Fin partSize)
  deriving DecidableEq

@[ext] theorem ThreeDMInstance.ext {H₁ H₂ : ThreeDMInstance}
    (hp : H₁.partSize = H₂.partSize) (he : HEq H₁.edges H₂.edges) : H₁ = H₂ := by
  cases H₁; cases H₂; simp only at hp he; subst hp; cases he; rfl

private abbrev Cube (p : ℕ) : Type := Fin p × Fin p × Fin p
namespace ThreeDMInstance
/-- `M` is a matching in `H` if `M ⊆ H.edges` and distinct triples disagree in all coordinates. -/
def IsMatching (H : ThreeDMInstance)
    (M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)) : Prop :=
  M ⊆ H.edges ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
    (∀ a ∈ M, ∀ b ∈ M, a.2.1 = b.2.1 → a = b) ∧ ∀ a ∈ M, ∀ b ∈ M, a.2.2 = b.2.2 → a = b

lemma isMatching_def (H : ThreeDMInstance)
    (M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)) :
    H.IsMatching M = (M ⊆ H.edges ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
      (∀ a ∈ M, ∀ b ∈ M, a.2.1 = b.2.1 → a = b) ∧ ∀ a ∈ M, ∀ b ∈ M, a.2.2 = b.2.2 → a = b) := rfl

@[simp, grind =] lemma isMatching_iff {H : ThreeDMInstance}
    {M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)} :
    H.IsMatching M ↔ M ⊆ H.edges ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
      (∀ a ∈ M, ∀ b ∈ M, a.2.1 = b.2.1 → a = b) ∧ ∀ a ∈ M, ∀ b ∈ M, a.2.2 = b.2.2 → a = b :=
  Iff.rfl

/-- Decidability of `ThreeDMInstance.IsMatching`. -/
instance instDecidableIsMatching (H : ThreeDMInstance)
    (M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)) :
    Decidable (H.IsMatching M) :=
  @instDecidableAnd _ _ (Finset.instDecidableRelSubset M H.edges) <|
    @instDecidableAnd _ _ (@Finset.decidableDforallFinset _ M _ fun _ _ ↦
      @Finset.decidableDforallFinset _ M _ fun _ _ ↦ inferInstance) <|
    @instDecidableAnd _ _ (@Finset.decidableDforallFinset _ M _ fun _ _ ↦
      @Finset.decidableDforallFinset _ M _ fun _ _ ↦ inferInstance)
      (@Finset.decidableDforallFinset _ M _ fun _ _ ↦
        @Finset.decidableDforallFinset _ M _ fun _ _ ↦ inferInstance)

/-- `M` is a perfect matching of `H` if `M` is a matching of cardinality `H.partSize`. -/
def IsPerfectMatching (H : ThreeDMInstance)
    (M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)) : Prop :=
  H.IsMatching M ∧ M.card = H.partSize

lemma isPerfectMatching_def (H : ThreeDMInstance)
    (M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)) :
    H.IsPerfectMatching M = (H.IsMatching M ∧ M.card = H.partSize) := rfl

@[simp, grind =] lemma isPerfectMatching_iff {H : ThreeDMInstance}
    {M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)} :
    H.IsPerfectMatching M ↔ H.IsMatching M ∧ M.card = H.partSize := Iff.rfl

/-- Decidability of `ThreeDMInstance.IsPerfectMatching`. -/
instance instDecidableIsPerfectMatching (H : ThreeDMInstance)
    (M : Finset (Fin H.partSize × Fin H.partSize × Fin H.partSize)) :
    Decidable (H.IsPerfectMatching M) :=
  inferInstanceAs (Decidable (H.IsMatching M ∧ M.card = H.partSize))

/-- `H` admits a perfect matching if some `M` satisfies `H.IsPerfectMatching M`. -/
def HasPerfectMatching (H : ThreeDMInstance) : Prop := ∃ M, H.IsPerfectMatching M

lemma hasPerfectMatching_def (H : ThreeDMInstance) :
    H.HasPerfectMatching = (∃ M, H.IsPerfectMatching M) := rfl

@[simp, grind =] lemma hasPerfectMatching_iff {H : ThreeDMInstance} :
    H.HasPerfectMatching ↔ ∃ M, H.IsPerfectMatching M := Iff.rfl

/-- Decidability of `ThreeDMInstance.HasPerfectMatching` by searching `H.edges.powerset`. -/
instance instDecidableHasPerfectMatching (H : ThreeDMInstance) : Decidable H.HasPerfectMatching :=
  decidable_of_iff (∃ M ∈ H.edges.powerset, H.IsPerfectMatching M)
    ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩, fun ⟨M, hM⟩ ↦ ⟨M, Finset.mem_powerset.mpr hM.1.1, hM⟩⟩

/-- Bijective coordinate parameterization of `HasPerfectMatching`. -/
theorem hasPerfectMatching_iff_exists_bijective (H : ThreeDMInstance) : H.HasPerfectMatching ↔
    ∃ f : Fin H.partSize → Fin H.partSize × Fin H.partSize × Fin H.partSize,
      (∀ j, f j ∈ H.edges) ∧ Function.Bijective (fun j ↦ (f j).1) ∧
      Function.Bijective (fun j ↦ (f j).2.1) ∧ Function.Bijective (fun j ↦ (f j).2.2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, ⟨hsub, hx, hy, hz⟩, hcard⟩
    let ev : Fin H.partSize ≃ M := Fintype.equivOfCardEq (by simp [hcard])
    have hb {π : Cube H.partSize → Fin H.partSize} (hπ : ∀ a ∈ M, ∀ b ∈ M, π a = π b → a = b) :
        Function.Bijective (fun j ↦ π (ev j).1) :=
      Finite.injective_iff_bijective.mp fun _ _ h ↦
        ev.injective (Subtype.ext (hπ _ (ev _).2 _ (ev _).2 h))
    exact ⟨fun j ↦ (ev j).1, fun j ↦ hsub (ev j).2, hb hx, hb hy, hb hz⟩
  · rintro ⟨f, hf_mem, hbx, hby, hbz⟩
    have himg {π : Cube H.partSize → Fin H.partSize} (hπ : Function.Injective (fun j ↦ π (f j)))
        (a) (ha : a ∈ Finset.univ.image f) (b) (hb : b ∈ Finset.univ.image f) (h : π a = π b) :
        a = b := by
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb; exact congrArg f (hπ h)
    refine ⟨Finset.univ.image f, ⟨fun e he ↦ ?_, himg hbx.1, himg hby.1, himg hbz.1⟩, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hf_mem j
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hbx.1 (congrArg Prod.fst h)),
        Finset.card_univ, Fintype.card_fin]
end ThreeDMInstance

/-- The canonical Three-Dimensional Matching decision language over `ThreeDMInstance`. -/
def threeDMLanguage : Set ThreeDMInstance := {H | H.HasPerfectMatching}

lemma threeDMLanguage_def : threeDMLanguage = {H : ThreeDMInstance | H.HasPerfectMatching} := rfl

@[simp, grind =] lemma mem_threeDMLanguage_iff {H : ThreeDMInstance} :
    H ∈ threeDMLanguage ↔ H.HasPerfectMatching := Iff.rfl

theorem zero_partSize_mem_threeDMLanguage (H : ThreeDMInstance) (h0 : H.partSize = 0) :
    H ∈ threeDMLanguage := ⟨∅, ⟨Finset.empty_subset _, by simp, by simp, by simp⟩, by simp [h0]⟩

theorem not_mem_threeDMLanguage_of_card_edges_lt (H : ThreeDMInstance)
    (hlt : H.edges.card < H.partSize) : H ∉ threeDMLanguage := fun ⟨_, hM, hcard⟩ ↦
  Nat.lt_irrefl _ ((hcard.symm.trans_le (Finset.card_le_card hM.1)).trans_lt hlt)

/-- Concrete positive 3DM witness with `partSize = 2` and disjoint triples `(0,0,0), (1,1,1)`. -/
def yesWitnessThreeDM : ThreeDMInstance := ⟨2, {(0, 0, 0), (1, 1, 1)}⟩

/-- Concrete negative 3DM witness with `partSize = 2` and triples `(0,0,0), (0,1,1)`. -/
def noWitnessThreeDM : ThreeDMInstance := ⟨2, {(0, 0, 0), (0, 1, 1)}⟩

theorem yesWitnessThreeDM_mem : yesWitnessThreeDM ∈ threeDMLanguage :=
  mem_threeDMLanguage_iff.mpr (by decide)

theorem noWitnessThreeDM_not_mem : noWitnessThreeDM ∉ threeDMLanguage :=
  mt mem_threeDMLanguage_iff.mp (by decide)

theorem exists_mem_and_not_mem_threeDMLanguage :
    ∃ H₁ H₂ : ThreeDMInstance, H₁ ∈ threeDMLanguage ∧ H₂ ∉ threeDMLanguage :=
  ⟨yesWitnessThreeDM, noWitnessThreeDM, yesWitnessThreeDM_mem, noWitnessThreeDM_not_mem⟩

/-! ### Section 2: Canonical Encoding and Polynomial-Time Extractors -/
/-- Row-major `p^3`-bit adjacency tensor encoding of `H : ThreeDMInstance`. -/
def encodeThreeDMTensor (H : ThreeDMInstance) : List Bool :=
  (List.finRange H.partSize).flatMap fun x ↦ (List.finRange H.partSize).flatMap fun y ↦
    (List.finRange H.partSize).map fun z ↦ decide ((x, y, z) ∈ H.edges)

lemma encodeThreeDMTensor_def (H : ThreeDMInstance) :
    encodeThreeDMTensor H = (List.finRange H.partSize).flatMap fun x ↦
      (List.finRange H.partSize).flatMap fun y ↦
        (List.finRange H.partSize).map fun z ↦ decide ((x, y, z) ∈ H.edges) := rfl

@[simp, grind =] lemma length_encodeThreeDMTensor (H : ThreeDMInstance) :
    (encodeThreeDMTensor H).length = H.partSize * H.partSize * H.partSize := by
  simp [encodeThreeDMTensor_def, List.length_flatMap, Nat.mul_assoc]

/-- Canonical bit-and-unary encoding of `H : ThreeDMInstance` over `Bool ⊕ Unit`. -/
def encodeThreeDM (H : ThreeDMInstance) : List (Bool ⊕ Unit) :=
  encodeProdList (id : List Bool → List Bool) unaryUnit (encodeThreeDMTensor H, H.partSize)

lemma encodeThreeDM_def (H : ThreeDMInstance) :
    encodeThreeDM H = (encodeThreeDMTensor H).map Sum.inl ++ (unaryUnit H.partSize).map Sum.inr :=
  encodeProdList_apply (id : List Bool → List Bool) unaryUnit (encodeThreeDMTensor H) H.partSize

@[simp, grind =] lemma encodeThreeDM_apply (p : ℕ) (E : Finset (Fin p × Fin p × Fin p)) :
    encodeThreeDM ⟨p, E⟩ =
      (encodeThreeDMTensor ⟨p, E⟩).map Sum.inl ++ (unaryUnit p).map Sum.inr :=
  encodeProdList_apply (id : List Bool → List Bool) unaryUnit (encodeThreeDMTensor ⟨p, E⟩) p

@[simp, grind =] lemma length_encodeThreeDM (H : ThreeDMInstance) :
    (encodeThreeDM H).length = H.partSize * H.partSize * H.partSize + H.partSize := by
  simp [encodeThreeDM_def]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeThreeDMTensor_getD_entry (H : ThreeDMInstance) (x y z : Fin H.partSize) :
    (encodeThreeDMTensor H).getD ((x.1 * H.partSize + y.1) * H.partSize + z.1) false =
      decide ((x, y, z) ∈ H.edges) := by
  have hyz : y.1 * H.partSize + z.1 < H.partSize * H.partSize := by
    have := y.2; have := z.2; nlinarith
  rw [show (x.1 * H.partSize + y.1) * H.partSize + z.1 =
      x.1 * (H.partSize * H.partSize) + (y.1 * H.partSize + z.1) by ring,
    List.getD_eq_getElem?_getD, encodeThreeDMTensor_def, getElem?_flatMap_const
      (m := H.partSize * H.partSize) (fun _ ↦ by simp [List.length_flatMap]) _ x.1 _ hyz]
  simp only [List.length_finRange, x.2, getElem?_pos, List.getElem_finRange, Option.bind_some]
  rw [getElem?_flatMap_const (m := H.partSize) (fun _ ↦ by simp) _ y.1 z.1 z.2]; simp [y.2, z.2]

/-- `encodeThreeDM` is injective on `ThreeDMInstance`. -/
theorem encodeThreeDM_injective : Function.Injective encodeThreeDM := by
  rintro ⟨p₁, E₁⟩ ⟨p₂, E₂⟩ h; have hp : p₁ = p₂ := by
    simpa [encodeThreeDM_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using
      congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
  subst hp; have hT : encodeThreeDMTensor ⟨p₁, E₁⟩ = encodeThreeDMTensor ⟨p₁, E₂⟩ := by
    simpa [encodeThreeDM_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  congr 1; ext ⟨x, y, z⟩
  have hent := congrArg (fun L ↦ L.getD ((x.1 * p₁ + y.1) * p₁ + z.1) false) hT
  rw [encodeThreeDMTensor_getD_entry ⟨p₁, E₁⟩ x y z,
    encodeThreeDMTensor_getD_entry ⟨p₁, E₂⟩ x y z] at hent; exact decide_eq_decide.mp hent
local notation "Poly" => ComputableInPolyTime
local notation "U" => unaryUnit
local notation "B" => encodeBool
section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → ℕ}
private lemma pfst [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (n) : Poly ea U (fun _ ↦ n) := computableInPolyTime_const _ _ n

private lemma padd (h₁ : Poly ea U f) (h₂ : Poly ea U g) : Poly ea U (fun x ↦ f x + g x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_add_unary

private lemma psub (h₁ : Poly ea U f) (h₂ : Poly ea U g) : Poly ea U (fun x ↦ f x - g x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_sub_unary

private lemma pmul (h₁ : Poly ea U f) (h₂ : Poly ea U g) : Poly ea U (fun x ↦ f x * g x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_mul_unary

private lemma pdiv (h₁ : Poly ea U f) (h₂ : Poly ea U g) : Poly ea U (fun x ↦ f x / g x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_div_unary

private lemma pmod (h₁ : Poly ea U f) (h₂ : Poly ea U g) : Poly ea U (fun x ↦ f x % g x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_mod_unary

private lemma plt (h₁ : Poly ea U f) (h₂ : Poly ea U g) :
    Poly ea B (fun x ↦ decide (f x < g x)) := (h₁.prodMk h₂).comp computableInPolyTime_lt_unary

private lemma peq (h₁ : Poly ea U f) (h₂ : Poly ea U g) :
    Poly ea B (fun x ↦ decide (f x = g x)) := (h₁.prodMk h₂).comp computableInPolyTime_eq_unary

private lemma pgetD {s : α → List Bool} (hs : Poly ea id s) (hg : Poly ea U g) :
    Poly ea B (fun x ↦ (s x).getD (g x) false) :=
  (hs.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators
theorem computableInPolyTime_partSize_threeDM :
    ComputableInPolyTime encodeThreeDM unaryUnit ThreeDMInstance.partSize :=
  (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit)).reencode fun H ↦ by
    simp [encodeThreeDM_def, List.filterMap_append, List.filterMap_map, Function.comp_def]

theorem computableInPolyTime_tensor_threeDM :
    ComputableInPolyTime encodeThreeDM (id : List Bool → List Bool) encodeThreeDMTensor :=
  (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode fun H ↦ by
    simp [encodeThreeDM_def, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- Totalized coordinate membership lookup on `H : ThreeDMInstance`. -/
def hasEdgeNat (H : ThreeDMInstance) (x y z : ℕ) : Bool :=
  if h : x < H.partSize ∧ y < H.partSize ∧ z < H.partSize then
    decide ((⟨x, h.1⟩, ⟨y, h.2.1⟩, ⟨z, h.2.2⟩) ∈ H.edges) else false

lemma hasEdgeNat_def (H : ThreeDMInstance) (x y z : ℕ) :
    hasEdgeNat H x y z = if h : x < H.partSize ∧ y < H.partSize ∧ z < H.partSize then
      decide ((⟨x, h.1⟩, ⟨y, h.2.1⟩, ⟨z, h.2.2⟩) ∈ H.edges) else false := rfl

@[simp, grind =] lemma hasEdgeNat_of_lt {H : ThreeDMInstance} {x y z : ℕ}
    (hx : x < H.partSize) (hy : y < H.partSize) (hz : z < H.partSize) :
    hasEdgeNat H x y z = decide ((⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) ∈ H.edges) := by
  simp [hasEdgeNat_def, hx, hy, hz]

lemma hasEdgeNat_eq_getD (H : ThreeDMInstance) (x y z : ℕ) :
    hasEdgeNat H x y z = ((decide (x < H.partSize) && decide (y < H.partSize) &&
      decide (z < H.partSize)) &&
      (encodeThreeDMTensor H).getD ((x * H.partSize + y) * H.partSize + z) false) := by
  by_cases hx : x < H.partSize <;> by_cases hy : y < H.partSize <;> by_cases hz : z < H.partSize
  · rw [hasEdgeNat_of_lt hx hy hz, ← encodeThreeDMTensor_getD_entry H ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩]
    simp [hx, hy, hz]
  all_goals simp [hasEdgeNat_def, hx, hy, hz]

theorem computableInPolyTime_hasEdgeNat : ComputableInPolyTime
    (encodeProdList (encodeProdList (encodeProdList encodeThreeDM unaryUnit) unaryUnit) unaryUnit)
    encodeBool (fun q ↦ hasEdgeNat q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let enc3 := encodeProdList (encodeProdList (encodeProdList encodeThreeDM U) U) U
  have hH : Poly enc3 encodeThreeDM (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hp := hH.comp computableInPolyTime_partSize_threeDM
  have hT := hH.comp computableInPolyTime_tensor_threeDM
  have hx : Poly enc3 U (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hy : Poly enc3 U (fun q ↦ q.1.2) := pfst.comp psnd; have hz : Poly enc3 U Prod.snd := psnd
  exact ((((plt hx hp).and (plt hy hp)).and (plt hz hp)).and
    (pgetD hT (padd (pmul (padd (pmul hx hp) hy) hp) hz))).of_eq fun _ ↦
      (hasEdgeNat_eq_getD _ _ _ _).symm

/-! ### Section 3: $\mathrm{NP}$ Membership of Three-Dimensional Matching -/
private def cubeEquiv (p : ℕ) : Cube p ≃ Fin (p * p * p) where
  toFun e := ⟨(e.1.1 * p + e.2.1.1) * p + e.2.2.1, by
    have := e.1.2; have : e.2.1.1 * p + e.2.2.1 < p * p := by
      have := e.2.1.2; have := e.2.2.2; nlinarith
    rw [show (e.1.1 * p + e.2.1.1) * p + e.2.2.1 =
        e.1.1 * (p * p) + (e.2.1.1 * p + e.2.2.1) by ring,
      show p * p * p = p * (p * p) by ring]; nlinarith⟩
  invFun k :=
    have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 ((by simp [h0] : p * p * p = 0) ▸ k)
    (⟨k.1 / (p * p), (Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hp)).mpr
        (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using k.2)⟩,
     ⟨(k.1 / p) % p, Nat.mod_lt _ hp⟩, ⟨k.1 % p, Nat.mod_lt _ hp⟩)
  left_inv := fun ⟨x, y, z⟩ ↦ by
    have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ x)
    have h1 : ((x.1 * p + y.1) * p + z.1) / p = x.1 * p + y.1 := by
      rw [Nat.mul_comm (x.1 * p + y.1) p, Nat.mul_add_div hp, Nat.div_eq_of_lt z.2, add_zero]
    have h2 : ((x.1 * p + y.1) * p + z.1) / (p * p) = x.1 := by
      rw [← Nat.div_div_eq_div_mul, h1, Nat.mul_comm x.1 p, Nat.mul_add_div hp,
        Nat.div_eq_of_lt y.2, add_zero]
    have hm1 : (((x.1 * p + y.1) * p + z.1) / p) % p = y.1 := by
      rw [h1, Nat.mul_comm x.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2]
    have hm2 : ((x.1 * p + y.1) * p + z.1) % p = z.1 := by
      rw [Nat.mul_comm (x.1 * p + y.1) p, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2]
    ext <;> simp [h2, hm1, hm2]
  right_inv k := by
    ext; dsimp only; rw [← Nat.div_div_eq_div_mul, Nat.mul_comm (k.1 / p / p) p, Nat.div_add_mod,
      Nat.mul_comm (k.1 / p) p, Nat.div_add_mod]

private lemma count_range_cube_filter (p : ℕ) (P : ℕ → Bool) :
    ((List.range (p * p * p)).filter P).length =
      ((Finset.univ : Finset (Cube p)).filter (fun e ↦ P (cubeEquiv p e).1 = true)).card := by
  have hmap : List.range (p * p * p) = (List.finRange (p * p * p)).map Fin.val :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    show ((List.finRange (p * p * p)).filter (P ∘ Fin.val)).toFinset =
      (Finset.univ : Finset (Fin (p * p * p))).filter (fun k ↦ P k.1 = true) by
      ext k; simp [Function.comp_def]]
  exact Finset.card_bij (fun k _ ↦ (cubeEquiv p).symm k) (fun k hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ (cubeEquiv p).symm.injective h)
    (fun e he ↦ ⟨cubeEquiv p e, by simpa using he, (cubeEquiv p).symm_apply_apply e⟩)

private lemma fiber_card_one_of_inj {p : ℕ} {M : Finset (Cube p)} (hcard : M.card = p)
    {π : Cube p → Fin p} (hinj : ∀ a ∈ M, ∀ b ∈ M, π a = π b → a = b) (u : Fin p) :
    (M.filter fun e ↦ π e = u).card = 1 := by
  obtain ⟨⟨e, heM⟩, heu⟩ := ((Fintype.bijective_iff_injective_and_card (fun e : M ↦ π e.1)).mpr
    ⟨fun a b hab ↦ Subtype.ext (hinj _ a.2 _ b.2 hab), by simp [hcard]⟩).2 u
  exact Finset.card_eq_one.mpr ⟨e, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨heM, heu⟩, fun e' he' ↦
      hinj _ (Finset.mem_filter.mp he').1 _ heM ((Finset.mem_filter.mp he').2.trans heu.symm)⟩⟩

/-- `threeDMLanguage` belongs to `InNP encodeThreeDM`. -/
theorem threeDMLanguage_inNP : InNP encodeThreeDM threeDMLanguage := by
  let enc := encodeProdList encodeThreeDM (id : List Bool → List Bool)
  let encUK := encodeProdList (encodeProdList enc U) U
  have hp : Poly enc U (fun q ↦ q.1.partSize) := pfst.comp computableInPolyTime_partSize_threeDM
  have hp3 := pmul (pmul hp hp) hp; have hw : Poly enc id Prod.snd := psnd
  have hT := pfst.comp (ea := enc) computableInPolyTime_tensor_threeDM
  have hSub := hp3.forall_lt (((pgetD (pfst.comp hw)
    (psnd : Poly (encodeProdList enc U) U Prod.snd)).not).or (pgetD (pfst.comp hT) psnd))
  have hpUK : Poly encUK U (fun q ↦ q.1.1.1.partSize) := (pfst.comp pfst).comp hp
  have huUK : Poly encUK U (·.1.2) := pfst.comp psnd; have hkUK : Poly encUK U Prod.snd := psnd
  have hwk := pgetD ((pfst.comp pfst).comp hw) hkUK
  have hchkX := hp.forall_lt (peq ((pfst.comp hp3).count_lt
    (hwk.and (peq (pdiv hkUK (pmul hpUK hpUK)) huUK))) (pconst 1))
  have hchkY := hp.forall_lt (peq ((pfst.comp hp3).count_lt
    (hwk.and (peq (pmod (pdiv hkUK hpUK) hpUK) huUK))) (pconst 1))
  have hchkZ := hp.forall_lt (peq ((pfst.comp hp3).count_lt
    (hwk.and (peq (pmod hkUK hpUK) huUK))) (pconst 1))
  refine inNP_iff.mpr ⟨Polynomial.X, _, ((hSub.and hchkX).and hchkY).and hchkZ, fun H ↦ ?_⟩
  simp only [mem_threeDMLanguage_iff, Polynomial.eval_X, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range, Function.comp_apply]
  have hprojX : ∀ e, (cubeEquiv H.partSize e).1 / (H.partSize * H.partSize) = e.1.1 :=
    fun e ↦ congrArg (·.1.1) ((cubeEquiv H.partSize).left_inv e)
  have hprojY : ∀ e, ((cubeEquiv H.partSize e).1 / H.partSize) % H.partSize = e.2.1.1 :=
    fun e ↦ congrArg (·.2.1.1) ((cubeEquiv H.partSize).left_inv e)
  have hprojZ : ∀ e, (cubeEquiv H.partSize e).1 % H.partSize = e.2.2.1 :=
    fun e ↦ congrArg (·.2.2.1) ((cubeEquiv H.partSize).left_inv e)
  have hcnt_card (w : List Bool) (π : Cube H.partSize → Fin H.partSize) (f : ℕ → ℕ)
      (hf : ∀ e, f (cubeEquiv H.partSize e).1 = (π e).1) (u : Fin H.partSize) :
      ((List.range (H.partSize * H.partSize * H.partSize)).filter
        fun i ↦ w.getD i false && decide (f i = u.1)).length =
      ((Finset.univ.filter fun e ↦ w.getD (cubeEquiv H.partSize e).1 false = true).filter
        fun e ↦ π e = u).card := by
    rw [count_range_cube_filter H.partSize]; congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
      Fin.ext_iff]; rw [hf e]
  constructor
  · rintro ⟨M, ⟨hsub, hx, hy, hz⟩, hcard⟩; let w := encodeThreeDMTensor ⟨H.partSize, M⟩
    have hw_bit : ∀ e, w.getD (cubeEquiv H.partSize e).1 false = decide (e ∈ M) :=
      fun e ↦ encodeThreeDMTensor_getD_entry ⟨H.partSize, M⟩ e.1 e.2.1 e.2.2
    have hw_M : (Finset.univ.filter fun e ↦ w.getD (cubeEquiv H.partSize e).1 false = true) = M :=
      by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hw_bit, decide_eq_true_eq]
    refine ⟨w, by simp [w], ⟨⟨fun k hk ↦ ?_,
      fun u hu ↦ (hcnt_card w Prod.fst _ hprojX ⟨u, hu⟩).trans
        (hw_M.symm ▸ fiber_card_one_of_inj hcard hx ⟨u, hu⟩)⟩,
      fun u hu ↦ (hcnt_card w (·.2.1) _ hprojY ⟨u, hu⟩).trans
        (hw_M.symm ▸ fiber_card_one_of_inj hcard hy ⟨u, hu⟩)⟩,
      fun u hu ↦ (hcnt_card w (·.2.2) _ hprojZ ⟨u, hu⟩).trans
        (hw_M.symm ▸ fiber_card_one_of_inj hcard hz ⟨u, hu⟩)⟩
    let e := (cubeEquiv H.partSize).symm ⟨k, hk⟩
    have hk_eq : (cubeEquiv H.partSize e).1 = k :=
      congrArg Fin.val ((cubeEquiv H.partSize).apply_symm_apply ⟨k, hk⟩)
    rw [show w.getD k false = decide (e ∈ M) from hk_eq ▸ hw_bit e,
      show (encodeThreeDMTensor H).getD k false = decide (e ∈ H.edges) from
        hk_eq ▸ encodeThreeDMTensor_getD_entry H e.1 e.2.1 e.2.2]
    exact if he : e ∈ M then Or.inr (decide_eq_true (hsub he)) else Or.inl (decide_eq_false he)
  · rintro ⟨w, _, ⟨⟨hsub, hcX⟩, hcY⟩, hcZ⟩
    let M : Finset (Cube H.partSize) :=
      Finset.univ.filter fun e ↦ w.getD (cubeEquiv H.partSize e).1 false = true
    have hinj (π : Cube H.partSize → Fin H.partSize)
        (hf : ∀ u : Fin H.partSize, (M.filter fun e ↦ π e = u).card = 1)
        (a) (ha : a ∈ M) (b) (hb : b ∈ M) (h : π a = π b) : a = b :=
      Finset.card_le_one.mp (hf (π a)).le a (Finset.mem_filter.mpr ⟨ha, rfl⟩)
        b (Finset.mem_filter.mpr ⟨hb, h.symm⟩)
    have hfX (u : Fin H.partSize) : (M.filter fun e ↦ e.1 = u).card = 1 :=
      (hcnt_card w Prod.fst _ hprojX u).symm.trans (hcX u.1 u.2)
    refine ⟨M, ⟨fun e he ↦ ?_, hinj Prod.fst hfX,
      hinj (·.2.1) fun u ↦ (hcnt_card w (·.2.1) _ hprojY u).symm.trans (hcY u.1 u.2),
      hinj (·.2.2) fun u ↦ (hcnt_card w (·.2.2) _ hprojZ u).symm.trans (hcZ u.1 u.2)⟩, ?_⟩
    · have hw_e : w.getD (cubeEquiv H.partSize e).1 false = true := (Finset.mem_filter.mp he).2
      have hT_bit : (encodeThreeDMTensor H).getD (cubeEquiv H.partSize e).1 false =
          decide (e ∈ H.edges) := encodeThreeDMTensor_getD_entry H e.1 e.2.1 e.2.2
      rcases hsub (cubeEquiv H.partSize e).1 (cubeEquiv H.partSize e).2 with h | h
      · exact Bool.noConfusion (h.symm.trans hw_e)
      · exact of_decide_eq_true (hT_bit.symm.trans h)
    · rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun e _ ↦ Finset.mem_univ e.1)]; simp [hfX]

/-! ### Section 4: Garey–Johnson Reduction `3-SAT ≤_m^p 3DM` and $\mathrm{NP}$-Completeness -/
private def clauseSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

private def clauseSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

private lemma clauseSlotVar_lt {Φ : ThreeSATInstance} {j} (hj : j < Φ.clauses.length) (r) :
    clauseSlotVar Φ j r < Φ.numVars := by
  by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;> simp [clauseSlotVar, hr0, hr1, hj]

private lemma clause_satisfies_of_slot {Φ : ThreeSATInstance} {j} (hj : j < Φ.clauses.length)
    (r : ℕ) (τ : Fin Φ.numVars → Bool)
    (h : τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩ = clauseSlotPol Φ j r) :
    (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]; by_cases hr0 : r = 0
  · exact Or.inl (by simpa [clauseSlotVar, clauseSlotPol, hr0, hj] using h)
  · by_cases hr1 : r = 1
    · exact Or.inr (Or.inl (by simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h))
    · exact Or.inr (Or.inr (by simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h))

private lemma exists_slot_of_clause_satisfies {Φ : ThreeSATInstance} {j}
    (hj : j < Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    ∃ r : Fin 3, τ ⟨clauseSlotVar Φ j r.1, clauseSlotVar_lt hj r.1⟩ = clauseSlotPol Φ j r.1 := by
  rw [ThreeSATClause.satisfies_iff] at hsat; rcases hsat with h | h | h
  · exact ⟨0, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨1, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨2, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩

/-- Boolean edge predicate for the Garey–Johnson 3-SAT-to-3DM reduction on `(x, y, z) : ℕ³`. -/
def threeSATToThreeDMEdge (Φ : ThreeSATInstance) (x y z : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length
  if y < n * m then (decide (x = y) && decide (z = 2 * y)) ||
    (decide (x = (y / m) * m + (y % m + 1) % m) && decide (z = 2 * y + 1))
  else if y < n * m + m then let j := y - n * m; decide (x = y) &&
    (decide (z = 2 * (clauseLit1Var Φ j * m + j) + (if clauseLit1Pol Φ j then 1 else 0)) ||
     decide (z = 2 * (clauseLit2Var Φ j * m + j) + (if clauseLit2Pol Φ j then 1 else 0)) ||
     decide (z = 2 * (clauseLit3Var Φ j * m + j) + (if clauseLit3Pol Φ j then 1 else 0)))
  else decide (x = y)

/-- Garey–Johnson polynomial-time reduction from `ThreeSATInstance` to `ThreeDMInstance`. -/
def threeSATToThreeDM (Φ : ThreeSATInstance) : ThreeDMInstance :=
  ⟨2 * Φ.numVars * Φ.clauses.length,
    Finset.univ.filter fun e ↦ threeSATToThreeDMEdge Φ e.1.1 e.2.1.1 e.2.2.1 = true⟩

@[simp, grind =] lemma threeSATToThreeDM_partSize (Φ : ThreeSATInstance) :
    (threeSATToThreeDM Φ).partSize = 2 * Φ.numVars * Φ.clauses.length := rfl

@[simp, grind =] lemma mem_edges_threeSATToThreeDM_iff (Φ : ThreeSATInstance)
    (e : Fin (threeSATToThreeDM Φ).partSize × Fin (threeSATToThreeDM Φ).partSize ×
      Fin (threeSATToThreeDM Φ).partSize) :
    e ∈ (threeSATToThreeDM Φ).edges ↔ threeSATToThreeDMEdge Φ e.1.1 e.2.1.1 e.2.2.1 = true := by
  have hedges : (threeSATToThreeDM Φ).edges =
      Finset.univ.filter fun e ↦ threeSATToThreeDMEdge Φ e.1.1 e.2.1.1 e.2.2.1 = true := rfl
  rw [hedges, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

private lemma clause_z_iff_slot (Φ : ThreeSATInstance) (m j z : ℕ) :
    ((decide (z = 2 * (clauseLit1Var Φ j * m + j) + (if clauseLit1Pol Φ j then 1 else 0)) ||
      decide (z = 2 * (clauseLit2Var Φ j * m + j) + (if clauseLit2Pol Φ j then 1 else 0)) ||
      decide (z = 2 * (clauseLit3Var Φ j * m + j) + (if clauseLit3Pol Φ j then 1 else 0))) =
        true) ↔ ∃ r : Fin 3,
      z = 2 * (clauseSlotVar Φ j r.1 * m + j) + (if clauseSlotPol Φ j r.1 then 1 else 0) := by
  simp only [Bool.or_eq_true, decide_eq_true_eq]; refine ⟨?_, ?_⟩
  · rintro ((h | h) | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨⟨r, hr⟩, h⟩; rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

private lemma ring_clause_z_ne {n m y : ℕ} (hm : 0 < m) (hy : y < n * m) (τ : Fin n → Bool)
    (v : Fin n) (j : Fin m) (pol : Bool) (hτ : τ v = pol) :
    (if τ ⟨y / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hy)⟩ then 2 * y
      else 2 * y + 1) ≠ 2 * (v.1 * m + j.1) + (if pol then 1 else 0) := by
  intro heq
  set v₁ : Fin n := ⟨y / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hy)⟩
  have hy_eq : y = v.1 * m + j.1 := by
    cases h1 : τ v₁ <;> cases pol <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at heq <;>
      omega
  have hv_eq : v₁ = v := Fin.ext (by
    dsimp only [v₁]; rw [hy_eq, Nat.mul_comm v.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2,
      add_zero])
  rw [hv_eq, hτ] at heq; cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> omega

private lemma succ_mod_inj {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a + 1) % m = (b + 1) % m) : a = b := by
  by_cases h1 : a + 1 = m <;> by_cases h2 : b + 1 = m
  · omega
  · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Soundness and completeness of the Garey–Johnson reduction. -/
theorem threeSATToThreeDM_mem_iff (Φ : ThreeSATInstance) :
    threeSATToThreeDM Φ ∈ threeDMLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_threeDMLanguage_iff, ThreeDMInstance.hasPerfectMatching_iff_exists_bijective,
    mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  simp only [mem_edges_threeSATToThreeDM_iff]; dsimp only [threeSATToThreeDM_partSize]
  set n := Φ.numVars; set m := Φ.clauses.length; set p := 2 * n * m
  have hp_nm : p = 2 * (n * m) := Nat.mul_assoc 2 n m
  have hnm_eq : Φ.numVars = n ∧ Φ.clauses.length = m := ⟨rfl, rfl⟩
  by_cases hm0 : m = 0
  · have hp0 : p = 0 := by simp [p, hm0]
    exact ⟨fun _ ↦ ⟨fun _ ↦ false, by simp [List.eq_nil_of_length_eq_zero hm0]⟩, fun _ ↦
      ⟨fun j ↦ Fin.elim0 (hp0 ▸ j), fun j ↦ Fin.elim0 (hp0 ▸ j),
        Finite.injective_iff_bijective.mp fun j ↦ Fin.elim0 (hp0 ▸ j),
        Finite.injective_iff_bijective.mp fun j ↦ Fin.elim0 (hp0 ▸ j),
        Finite.injective_iff_bijective.mp fun j ↦ Fin.elim0 (hp0 ▸ j)⟩⟩
  have hm : 0 < m := Nat.pos_of_ne_zero hm0; by_cases hn0 : n = 0
  · exact Fin.elim0 ((hn0 ▸ (Φ.clauses[0]'hm) : ThreeSATClause 0)).1.1
  have hn : 0 < n := Nat.pos_of_ne_zero hn0; have hnmm_le : n * m + m ≤ p := by nlinarith
  classical refine ⟨?_, ?_⟩
  · rintro ⟨f, hf_mem, hbx, hby, hbz⟩; let σY := Equiv.ofBijective (fun i ↦ (f i).2.1) hby
    let g (y : Fin p) := f (σY.symm y)
    have hgx := hbx.1.comp σY.symm.injective; have hgz := hbz.1.comp σY.symm.injective
    have hg_edge (y : Fin p) : threeSATToThreeDMEdge Φ (g y).1.1 y.1 (g y).2.2.1 = true := by
      have h := hf_mem (σY.symm y)
      rwa [show (f (σY.symm y)).2.1 = y from σY.apply_symm_apply y] at h
    have hring_lt (v : Fin n) (j : ℕ) : v.1 * m + j % m < n * m := by
      have := v.2; have := Nat.mod_lt j hm; nlinarith
    let yRing (v : Fin n) (j : ℕ) : Fin p := ⟨v.1 * m + j % m, (hring_lt v j).trans_le (by omega)⟩
    have hring_cases (v : Fin n) (j : ℕ) :
        ((g (yRing v j)).1.1 = v.1 * m + j % m ∧ (g (yRing v j)).2.2.1 = 2 * (v.1 * m + j % m)) ∨
        ((g (yRing v j)).1.1 = v.1 * m + (j + 1) % m ∧
          (g (yRing v j)).2.2.1 = 2 * (v.1 * m + j % m) + 1) := by
      have h := hg_edge (yRing v j); have hy_lt : (yRing v j).1 < n * m := hring_lt v j
      dsimp only [threeSATToThreeDMEdge] at h
      simp only [hnm_eq.1, hnm_eq.2, hy_lt, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, yRing] at h
      rwa [show (v.1 * m + j % m) / m = v.1 by rw [Nat.mul_comm v.1 m, Nat.mul_add_div hm,
          Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero],
        show ((v.1 * m + j % m) % m + 1) % m = (j + 1) % m by
          rw [Nat.mul_comm v.1 m, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_add_mod]] at h
    let isTrue (v : Fin n) (j : ℕ) : Prop := (g (yRing v j)).2.2.1 = 2 * (v.1 * m + j % m)
    have hstep (v : Fin n) (j : ℕ) (hnot : ¬ isTrue v j) (htrue : isTrue v (j + 1)) : False := by
      rcases hring_cases v j with ⟨_, hz1⟩ | ⟨hx1, _⟩
      · exact hnot hz1
      rcases hring_cases v (j + 1) with ⟨hx2, _⟩ | ⟨_, _⟩
      · have hy_eq : yRing v j = yRing v (j + 1) := hgx (Fin.ext (hx1.trans hx2.symm))
        have ht : (g (yRing v (j + 1))).2.2.1 = 2 * (yRing v (j + 1)).1 := htrue
        rw [← hy_eq] at ht; exact hnot ht
      · have ht : (g (yRing v (j + 1))).2.2.1 = 2 * (v.1 * m + (j + 1) % m) := htrue; omega
    have hiter (v : Fin n) (j d : ℕ) (hnot : ¬ isTrue v j) : ¬ isTrue v (j + d) :=
      Nat.rec hnot (fun _ ih ↦ hstep v _ ih) d
    have hsync (v : Fin n) (j : ℕ) (hj : j < m) : isTrue v j ↔ isTrue v 0 :=
      ⟨fun htj ↦ by by_contra hn0'; exact hiter v 0 j hn0' (by simpa using htj), fun ht0 ↦ by
        by_contra hnj; have h := hiter v j (m - j) hnj; rw [Nat.add_sub_of_le hj.le] at h
        exact h (by simpa [isTrue, show yRing v m = yRing v 0 from Fin.ext (by simp [yRing])]
          using ht0)⟩
    refine ⟨fun v ↦ decide (isTrue v 0), fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    let yc : Fin p := ⟨n * m + j, (Nat.add_lt_add_left hj (n * m)).trans_le hnmm_le⟩
    have hc_edge := hg_edge yc; dsimp only [threeSATToThreeDMEdge] at hc_edge
    simp only [hnm_eq.1, hnm_eq.2, show ¬ yc.1 < n * m by dsimp only [yc]; omega,
      show yc.1 < n * m + m by dsimp only [yc]; omega, ↓reduceIte, Bool.and_eq_true] at hc_edge
    rw [show yc.1 - n * m = j by dsimp only [yc]; omega] at hc_edge
    obtain ⟨r, hzr⟩ := (clause_z_iff_slot Φ m j (g yc).2.2.1).mp hc_edge.2
    let vr : Fin n := ⟨clauseSlotVar Φ j r.1, clauseSlotVar_lt hj r.1⟩
    have hz_ne : (g (yRing vr j)).2.2.1 ≠ (g yc).2.2.1 := fun h ↦ by
      have hv := congrArg Fin.val (hgz (Fin.ext h)); have := hring_lt vr j
      dsimp only [yRing, yc] at hv; omega
    refine clause_satisfies_of_slot hj r.1 _ ?_; cases hpol : clauseSlotPol Φ j r.1
    · simp only [hpol, Bool.false_eq_true, ↓reduceIte, add_zero] at hzr
      exact decide_eq_false ((hsync vr j hj).not.mp fun ht ↦
        hz_ne ((ht.trans (by rw [Nat.mod_eq_of_lt hj])).trans hzr.symm))
    · simp only [hpol, ↓reduceIte] at hzr; rcases hring_cases vr j with ⟨_, hz1⟩ | ⟨_, hz1⟩
      · exact decide_eq_true ((hsync vr j hj).mp hz1)
      · exact (hz_ne ((hz1.trans (by rw [Nat.mod_eq_of_lt hj])).trans hzr.symm)).elim
  · rintro ⟨τ, hτ⟩; let varIdx (y : ℕ) (hy : y < n * m) : Fin n :=
      ⟨y / m, (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using hy)⟩
    have hcl (j : Fin m) :=
      exists_slot_of_clause_satisfies j.2 (hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2))
    let pickSlot (j : Fin m) : Fin 3 := Classical.choose (hcl j)
    have hpickSlot (j : Fin m) := Classical.choose_spec (hcl j)
    let z0 (y : Fin p) : Fin p := if hy1 : y.1 < n * m then
        ⟨if τ (varIdx y.1 hy1) then 2 * y.1 else 2 * y.1 + 1, by split_ifs <;> omega⟩
      else if hy2 : y.1 < n * m + m then
        let j : Fin m := ⟨y.1 - n * m, by omega⟩; let r := pickSlot j
        ⟨2 * (clauseSlotVar Φ j.1 r.1 * m + j.1) + (if clauseSlotPol Φ j.1 r.1 then 1 else 0), by
          have : clauseSlotVar Φ j.1 r.1 * m + j.1 < n * m := by
            have := clauseSlotVar_lt j.2 r.1; have := j.2; nlinarith
          split_ifs <;> omega⟩ else y
    let S0 : Finset (Fin p) := Finset.univ.filter fun y : Fin p ↦ y.1 < n * m + m
    have hz0_inj : Set.InjOn z0 S0 := by
      intro y₁ hy₁ y₂ hy₂ hz_eq
      simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      have hzv := congrArg Fin.val hz_eq
      by_cases h1 : y₁.1 < n * m <;> by_cases h2 : y₂.1 < n * m
      · simp only [z0, h1, h2, ↓reduceDIte] at hzv; split_ifs at hzv <;> exact Fin.ext (by omega)
      · simp only [z0, h1, h2, hy₂, ↓reduceDIte] at hzv
        exact (ring_clause_z_ne hm h1 τ _ ⟨y₂.1 - n * m, by omega⟩ _ (hpickSlot _) hzv).elim
      · simp only [z0, h1, h2, hy₁, ↓reduceDIte] at hzv
        exact (ring_clause_z_ne hm h2 τ _ ⟨y₁.1 - n * m, by omega⟩ _ (hpickSlot _) hzv.symm).elim
      · simp only [z0, h1, h2, hy₁, hy₂, ↓reduceDIte] at hzv
        have hdiv (j : Fin m) : ((2 * (clauseSlotVar Φ j.1 (pickSlot j).1 * m + j.1) +
              if clauseSlotPol Φ j.1 (pickSlot j).1 then 1 else 0) / 2) % m = j.1 := by
          rw [show (2 * (clauseSlotVar Φ j.1 (pickSlot j).1 * m + j.1) +
              if clauseSlotPol Φ j.1 (pickSlot j).1 then 1 else 0) / 2 =
              clauseSlotVar Φ j.1 (pickSlot j).1 * m + j.1 by split_ifs <;> omega,
            Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        have hj_eq := congrArg (fun k ↦ (k / 2) % m) hzv; change _ = _ at hj_eq
        rw [hdiv ⟨y₁.1 - n * m, by omega⟩, hdiv ⟨y₂.1 - n * m, by omega⟩] at hj_eq
        exact Fin.ext (by dsimp only at hj_eq; omega)
    let SG : Finset (Fin p) := Finset.univ \ S0
    let RZ : Finset (Fin p) := Finset.univ \ S0.image z0
    let gZ : SG ≃ RZ := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe]
      simp [SG, RZ, Finset.card_sdiff, Finset.card_image_of_injOn hz0_inj])
    let xFun (y : Fin p) : Fin p := if hy1 : y.1 < n * m then
        if τ (varIdx y.1 hy1) then y else ⟨(y.1 / m) * m + (y.1 % m + 1) % m, by
          have : (y.1 / m) * m + (y.1 % m + 1) % m < n * m := by
            have : y.1 / m < n := (varIdx y.1 hy1).2
            have := Nat.mod_lt (y.1 % m + 1) hm; nlinarith
          omega⟩ else y
    let zFun (y : Fin p) : Fin p :=
      if hyS : y ∈ S0 then z0 y else (gZ ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩⟩).1
    refine ⟨fun y ↦ (xFun y, y, zFun y), fun y ↦ ?_, ?_, Function.bijective_id, ?_⟩
    · dsimp only [threeSATToThreeDMEdge]; by_cases hy1 : y.1 < n * m
      · have hyS : y ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
        simp only [hnm_eq.1, hnm_eq.2, hy1, hyS, ↓reduceIte, xFun, zFun, z0, ↓reduceDIte]
        cases τ (varIdx y.1 hy1) <;> simp
      · by_cases hy2 : y.1 < n * m + m
        · have hyS : y ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy2⟩
          simp only [hnm_eq.1, hnm_eq.2, hy1, hy2, hyS, ↓reduceIte, xFun, zFun, z0, ↓reduceDIte,
            Bool.and_eq_true, decide_eq_true_eq, true_and]
          exact (clause_z_iff_slot Φ m (y.1 - n * m) _).mpr
            ⟨pickSlot ⟨y.1 - n * m, by omega⟩, rfl⟩
        · simp [hnm_eq.1, hnm_eq.2, hy1, hy2, xFun]
    · refine Finite.injective_iff_bijective.mp fun y₁ y₂ hx_eq ↦ ?_
      have hxv : (xFun y₁).1 = (xFun y₂).1 := congrArg Fin.val hx_eq
      have hx_lt (y : Fin p) (hy : y.1 < n * m) : (xFun y).1 < n * m := by
        simp only [xFun, hy, ↓reduceDIte]; split_ifs
        · exact hy
        · have : y.1 / m < n := (varIdx y.1 hy).2
          have := Nat.mod_lt (y.1 % m + 1) hm; dsimp only; nlinarith
      by_cases h1 : y₁.1 < n * m <;> by_cases h2 : y₂.1 < n * m
      · have hdiv_eq (y : Fin p) (hy : y.1 < n * m) : (xFun y).1 / m = y.1 / m := by
          simp only [xFun, hy, ↓reduceDIte]; split_ifs
          · rfl
          · dsimp only; rw [Nat.mul_comm (y.1 / m) m, Nat.mul_add_div hm,
              Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]
        have hv_eq : y₁.1 / m = y₂.1 / m := by rw [← hdiv_eq y₁ h1, hxv, hdiv_eq y₂ h2]
        have htau : τ (varIdx y₂.1 h2) = τ (varIdx y₁.1 h1) := congrArg τ (Fin.ext hv_eq).symm
        simp only [xFun, h1, h2, ↓reduceDIte] at hxv; rw [htau] at hxv
        cases htv : τ (varIdx y₁.1 h1)
        · simp only [htv, Bool.false_eq_true, ↓reduceIte] at hxv; rw [hv_eq] at hxv
          have hrem := succ_mod_inj (Nat.mod_lt y₁.1 hm) (Nat.mod_lt y₂.1 hm)
            (Nat.add_left_cancel hxv)
          exact Fin.ext (by rw [← Nat.div_add_mod y₁.1 m, ← Nat.div_add_mod y₂.1 m, hv_eq, hrem])
        · simp only [htv, ↓reduceIte] at hxv; exact Fin.ext hxv
      · have := hx_lt y₁ h1; rw [show (xFun y₂).1 = y₂.1 by simp [xFun, h2]] at hxv; omega
      · have := hx_lt y₂ h2; rw [show (xFun y₁).1 = y₁.1 by simp [xFun, h1]] at hxv; omega
      · exact (by simp [xFun, h1] : xFun y₁ = y₁).symm.trans (hx_eq.trans (by simp [xFun, h2]))
    · refine Finite.injective_iff_bijective.mp fun y₁ y₂ hz_eq ↦ ?_
      change zFun y₁ = zFun y₂ at hz_eq
      have hdisj (a) (ha : a ∈ S0) (b : SG) (h : z0 a = (gZ b).1) : False :=
        (Finset.mem_sdiff.mp (gZ b).2).2 (h ▸ Finset.mem_image_of_mem z0 ha)
      by_cases h1 : y₁ ∈ S0 <;> by_cases h2 : y₂ ∈ S0
      · exact hz0_inj h1 h2 (by simpa [zFun, h1, h2] using hz_eq)
      · exact (hdisj y₁ h1 ⟨y₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
          (by simpa [zFun, h1, h2] using hz_eq)).elim
      · exact (hdisj y₂ h2 ⟨y₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩
          (by simpa [zFun, h1, h2] using hz_eq.symm)).elim
      · have hval : (gZ ⟨y₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₁, h1⟩⟩).1 =
            (gZ ⟨y₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂, h2⟩⟩).1 := by
          simpa [zFun, h1, h2] using hz_eq
        exact congrArg Subtype.val (gZ.injective (Subtype.ext hval))

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g :=
  List.ext_getElem (by simp) fun i h₁ _ ↦ by simpa using h ⟨i, by simpa using h₁⟩

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

/-- `threeSATToThreeDM` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATToThreeDM :
    ComputableInPolyTime encodeThreeSAT encodeThreeDM threeSATToThreeDM := by
  let enc1 := encodeProdList encodeThreeSAT U; let enc2 := encodeProdList enc1 U
  let enc3 := encodeProdList enc2 U
  have hΦ : Poly enc3 encodeThreeSAT (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hx : Poly enc3 U (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hy : Poly enc3 U (·.1.2) := pfst.comp psnd; have hz : Poly enc3 U Prod.snd := psnd
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hnm := pmul hn hm; have hxy := peq hx hy; have hj := psub hy hnm; have hΦj := hΦ.prodMk hj
  have hxshift := padd (pmul (pdiv hy hm) hm) (pmod (padd (pmod hy hm) (pconst 1)) hm)
  have hring := (hxy.and (peq hz (pmul (pconst 2) hy))).or
    ((peq hx hxshift).and (peq hz (padd (pmul (pconst 2) hy) (pconst 1))))
  let litZ {v b} (hv : Poly enc1 U v) (hb : Poly enc1 B b) :=
    padd (pmul (pconst 2) (padd (pmul (hΦj.comp hv) hm) hj))
      (ComputableInPolyTime.ite (hΦj.comp hb) (pconst 1) (pconst 0))
  have hclause := hxy.and (((peq hz (litZ computableInPolyTime_clauseLit1Var
      computableInPolyTime_clauseLit1Pol)).or (peq hz (litZ computableInPolyTime_clauseLit2Var
        computableInPolyTime_clauseLit2Pol))).or (peq hz (litZ computableInPolyTime_clauseLit3Var
          computableInPolyTime_clauseLit3Pol)))
  have hedge : Poly enc3 B (fun q ↦ threeSATToThreeDMEdge q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (plt hy hnm) hring
      (ComputableInPolyTime.ite (plt hy (padd hnm hm)) hclause hxy)).of_eq fun q ↦ by
      dsimp only [threeSATToThreeDMEdge]
      by_cases h1 : q.1.2 < q.1.1.1.numVars * q.1.1.1.clauses.length <;>
        by_cases h2 : q.1.2 <
          q.1.1.1.numVars * q.1.1.1.clauses.length + q.1.1.1.clauses.length <;> simp [h1, h2]
  have hp0 : Poly encodeThreeSAT U (fun Φ ↦ 2 * Φ.numVars * Φ.clauses.length) :=
    pmul (pmul (pconst 2) computableInPolyTime_numVars_threeSAT)
      computableInPolyTime_numClauses_threeSAT
  have hp1 : Poly enc1 U (fun q ↦ 2 * q.1.numVars * q.1.clauses.length) := pfst.comp hp0
  have hp2 : Poly enc2 U (fun q ↦ 2 * q.1.1.numVars * q.1.1.clauses.length) := pfst.comp hp1
  have hbits := hp0.build_flatMap_bool (hp1.build_flatMap_bool (hp2.build_bool_list hedge))
  rcases computableInPolyTime_iff.mp (hbits.prodMk hp0) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun Φ ↦ ?_ }⟩
  have hT_eq : encodeThreeDMTensor (threeSATToThreeDM Φ) =
      (List.range (threeSATToThreeDM Φ).partSize).flatMap fun x ↦
        (List.range (threeSATToThreeDM Φ).partSize).flatMap fun y ↦
          (List.range (threeSATToThreeDM Φ).partSize).map fun z ↦
            threeSATToThreeDMEdge Φ x y z := by
    rw [encodeThreeDMTensor_def]
    refine flatMap_finRange_eq_range _ _ _ fun x ↦
      flatMap_finRange_eq_range _ _ _ fun y ↦ map_finRange_eq_range _ _ _ fun z ↦ ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact mem_edges_threeSATToThreeDM_iff Φ (x, y, z)
  simpa [encodeThreeDM_def, encodeProdList_apply, hT_eq, threeSATToThreeDM_partSize]
    using M.outputsFun Φ

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `threeDMLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_threeDM :
    PolyTimeManyOneReducible encodeThreeSAT encodeThreeDM threeSATLanguage threeDMLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨threeSATToThreeDM, computableInPolyTime_threeSATToThreeDM,
    fun Φ ↦ (threeSATToThreeDM_mem_iff Φ).symm⟩

/-- **Karp–Garey–Johnson Theorem**: `threeDMLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem threeDMLanguage_isNPHard : IsNPHard encodeThreeDM threeDMLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_threeDM

/-- **Karp–Garey–Johnson Theorem**: `threeDMLanguage` is $\mathrm{NP}$-complete. -/
theorem threeDMLanguage_isNPComplete : IsNPComplete encodeThreeDM threeDMLanguage :=
  IsNPComplete.of_threeSAT_reducible threeDMLanguage_inNP
    polyTimeManyOneReducible_threeSAT_threeDM

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Three-Dimensional Matching**. -/
theorem inP_threeDMLanguage_iff_eq : InP encodeThreeDM threeDMLanguage ↔
    {S : Set ThreeDMInstance | InP encodeThreeDM S} =
      {S : Set ThreeDMInstance | InNP encodeThreeDM S} :=
  threeDMLanguage_isNPComplete.inP_iff_eq

theorem threeSATToThreeDM_satWitness_mem :
    threeSATToThreeDM satWitnessThreeSAT ∈ threeDMLanguage :=
  (threeSATToThreeDM_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

theorem threeSATToThreeDM_unsatWitness_not_mem :
    threeSATToThreeDM unsatWitnessThreeSAT ∉ threeDMLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem ((threeSATToThreeDM_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
