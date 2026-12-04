module

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# MapReduce Coded Distributed Computing: Binary Words, Schemes, Task Evaluation, and Loads

This module develops the foundational mathematical framework for MapReduce-type coded distributed
computing over finite fields $\mathbb{F}_{2^V}$:

1. **Binary words and finite-field vector space bridge**: defines
   `PaperLib.InformationTheory.BitWord`, proves exact cardinality
   (`PaperLib.InformationTheory.card_bitWord`) and zero-length subsingleton structure
   (`PaperLib.InformationTheory.instSubsingletonBitWordZero`), constructs the canonical
   $\mathbb{F}_2$-linear isomorphism `PaperLib.InformationTheory.bitWordEquivGaloisField` with
   `GaloisField 2 ℓ` for `1 ≤ ℓ`, and defines the dependent concatenation equivalence
   `PaperLib.InformationTheory.bitWordSigmaEquiv` with product-cardinality formula
   `PaperLib.InformationTheory.card_pi_bitWord`.
2. **MapReduce coded distributed computing schemes and task evaluation**: defines
   `PaperLib.InformationTheory.MapReduceScheme` for `Q` output Reduce functions, `N` input files,
   intermediate-value bit-length `V`, and `K` computing nodes over `GaloisField 2 V`, proves
   exact task-level evaluation (`PaperLib.InformationTheory.MapReduceScheme.evalTask`,
   `PaperLib.InformationTheory.MapReduceScheme.evalTask_eq`), and constructs the converse
   task-to-scheme bridges (`PaperLib.InformationTheory.MapReduceScheme.ofTaskCodec`,
   `PaperLib.InformationTheory.MapReduceScheme.ofTaskCodecOfPos`).
3. **Storage, computation, communication, and execution-time metrics**: defines
   `PaperLib.InformationTheory.MapReduceScheme.totalStorage`,
   `PaperLib.InformationTheory.MapReduceScheme.peakCompLoad`,
   `PaperLib.InformationTheory.MapReduceScheme.totalCommBits`,
   `PaperLib.InformationTheory.MapReduceScheme.commLoad`,
   `PaperLib.InformationTheory.MapReduceScheme.maxReduceLoad`, and
   `PaperLib.InformationTheory.MapReduceScheme.execTime`, proving the file-coverage storage lower
   bound (`totalStorage_ge_of_cover`), the node-subset average-to-peak bound
   (`div_le_peakCompLoad_of_subset`), the per-node Reduce-load bound
   (`card_reduceFuncs_le_maxReduceLoad`), and nonnegativity.
4. **Canonical benchmark schemes and coded multicast gain**: constructs full replication
   (`PaperLib.InformationTheory.MapReduceScheme.replicateAll`), modular uncoded partitioning
   (`PaperLib.InformationTheory.MapReduceScheme.uncodedPartition`), and the 3-node coded
   MapReduce scheme (`PaperLib.InformationTheory.MapReduceScheme.codedTriad`) achieving
   communication load `1 / 6` at peak computation load `2 / 3`.

## Main definitions

- `PaperLib.InformationTheory.BitWord`, `PaperLib.InformationTheory.galoisFieldFinBasis`,
  `PaperLib.InformationTheory.bitWordEquivGaloisField`,
  `PaperLib.InformationTheory.bitWordSigmaIndexEquiv`,
  `PaperLib.InformationTheory.bitWordSigmaEquiv`
- `PaperLib.InformationTheory.MapReduceScheme`,
  `PaperLib.InformationTheory.MapReduceScheme.evalTask`,
  `PaperLib.InformationTheory.MapReduceScheme.ofTaskCodec`,
  `PaperLib.InformationTheory.MapReduceScheme.ofTaskCodecOfPos`
- `PaperLib.InformationTheory.MapReduceScheme.totalStorage`,
  `PaperLib.InformationTheory.MapReduceScheme.peakCompLoad`,
  `PaperLib.InformationTheory.MapReduceScheme.totalCommBits`,
  `PaperLib.InformationTheory.MapReduceScheme.commLoad`,
  `PaperLib.InformationTheory.MapReduceScheme.maxReduceLoad`,
  `PaperLib.InformationTheory.MapReduceScheme.execTime`
- `PaperLib.InformationTheory.MapReduceScheme.replicateAll`,
  `PaperLib.InformationTheory.MapReduceScheme.packFieldTuple`,
  `PaperLib.InformationTheory.MapReduceScheme.unpackFieldTuple`,
  `PaperLib.InformationTheory.MapReduceScheme.uncodedPartition`,
  `PaperLib.InformationTheory.MapReduceScheme.codedTriad`

## Main results

- `PaperLib.InformationTheory.card_bitWord`, `PaperLib.InformationTheory.natCard_bitWord`,
  `PaperLib.InformationTheory.card_pi_bitWord`
- `PaperLib.InformationTheory.MapReduceScheme.decode_encode`,
  `PaperLib.InformationTheory.MapReduceScheme.evalTask_eq`,
  `PaperLib.InformationTheory.MapReduceScheme.decode_ofTaskCodec`,
  `PaperLib.InformationTheory.MapReduceScheme.decode_ofTaskCodecOfPos`
- `PaperLib.InformationTheory.MapReduceScheme.totalStorage_ge_of_cover`,
  `PaperLib.InformationTheory.MapReduceScheme.peakCompLoad_le_one`,
  `PaperLib.InformationTheory.MapReduceScheme.div_le_peakCompLoad_of_subset`,
  `PaperLib.InformationTheory.MapReduceScheme.totalReduceFuncs_ge_of_cover`,
  `PaperLib.InformationTheory.MapReduceScheme.maxReduceLoad_le`,
  `PaperLib.InformationTheory.MapReduceScheme.card_reduceFuncs_le_maxReduceLoad`
- `PaperLib.InformationTheory.MapReduceScheme.commLoad_replicateAll`,
  `PaperLib.InformationTheory.MapReduceScheme.totalCommBits_uncodedPartition`,
  `PaperLib.InformationTheory.MapReduceScheme.commLoad_codedTriad`

## References

- S. Li, M. A. Maddah-Ali, Q. Yu, and A. S. Avestimehr, *A fundamental tradeoff between
  computation and communication in distributed computing*, IEEE Trans. Inform. Theory 64 (2018),
  no. 1, 109–128. DOI: `10.1109/tit.2017.2756959`.
- S. Li, M. A. Maddah-Ali, and A. S. Avestimehr, *A Unified Coding Framework for Distributed
  Computing with Straggling Servers*, IEEE Globecom Workshops (2016).
  DOI: `10.1109/glocomw.2016.7848828`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006. DOI: `10.1002/047174882x`.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977. ISBN: `0-444-85193-3`.
-/

public section

namespace PaperLib.InformationTheory

/-! ### 1. Binary words and finite-field vector space bridge -/

section BitWord

/-- A binary word of length `ℓ`, modeled as a length-`ℓ` tuple in `Fin ℓ → ZMod 2`. -/
@[expose] def BitWord (ℓ : ℕ) : Type :=
  Fin ℓ → ZMod 2

/-- Definitional unfolding of `PaperLib.InformationTheory.BitWord`. -/
lemma bitWord_def (ℓ : ℕ) : BitWord ℓ = (Fin ℓ → ZMod 2) := rfl

/-- Decidable equality on `BitWord ℓ`. -/
instance instDecidableEqBitWord (ℓ : ℕ) : DecidableEq (BitWord ℓ) :=
  inferInstanceAs (DecidableEq (Fin ℓ → ZMod 2))

/-- Finite-type instance on `BitWord ℓ`. -/
instance instFintypeBitWord (ℓ : ℕ) : Fintype (BitWord ℓ) :=
  inferInstanceAs (Fintype (Fin ℓ → ZMod 2))

/-- Default zero word in `BitWord ℓ`. -/
instance instInhabitedBitWord (ℓ : ℕ) : Inhabited (BitWord ℓ) :=
  inferInstanceAs (Inhabited (Fin ℓ → ZMod 2))

/-- Coordinatewise additive commutative group structure on `BitWord ℓ`. -/
instance instAddCommGroupBitWord (ℓ : ℕ) : AddCommGroup (BitWord ℓ) :=
  inferInstanceAs (AddCommGroup (Fin ℓ → ZMod 2))

/-- Coordinatewise `ZMod 2`-vector space structure on `BitWord ℓ`. -/
instance instModuleBitWord (ℓ : ℕ) : Module (ZMod 2) (BitWord ℓ) :=
  inferInstanceAs (Module (ZMod 2) (Fin ℓ → ZMod 2))

/-- Zero-length binary words form a subsingleton. -/
instance instSubsingletonBitWordZero : Subsingleton (BitWord 0) :=
  inferInstanceAs (Subsingleton (Fin 0 → ZMod 2))

/-- Extensionality for `BitWord ℓ` via coordinatewise equality. -/
@[ext]
theorem BitWord.ext {ℓ : ℕ} {u v : BitWord ℓ} (h : ∀ i : Fin ℓ, u i = v i) : u = v :=
  funext h

/-- Coordinatewise evaluation of the zero word `0 : BitWord ℓ`. -/
@[simp, grind =]
theorem bitWord_zero_apply (ℓ : ℕ) (i : Fin ℓ) : (0 : BitWord ℓ) i = 0 := rfl

/-- Coordinatewise evaluation of addition in `BitWord ℓ`. -/
@[simp, grind =]
theorem bitWord_add_apply {ℓ : ℕ} (u v : BitWord ℓ) (i : Fin ℓ) : (u + v) i = u i + v i := rfl

/-- Coordinatewise evaluation of subtraction in `BitWord ℓ`. -/
@[simp, grind =]
theorem bitWord_sub_apply {ℓ : ℕ} (u v : BitWord ℓ) (i : Fin ℓ) : (u - v) i = u i - v i := rfl

/-- Coordinatewise evaluation of negation in `BitWord ℓ`. -/
@[simp, grind =]
theorem bitWord_neg_apply {ℓ : ℕ} (u : BitWord ℓ) (i : Fin ℓ) : (-u) i = -u i := rfl

/-- Coordinatewise evaluation of scalar multiplication in `BitWord ℓ`. -/
@[simp, grind =]
theorem bitWord_smul_apply {ℓ : ℕ} (c : ZMod 2) (u : BitWord ℓ) (i : Fin ℓ) :
    (c • u) i = c * u i := rfl

/-- There are `2 ^ ℓ` binary words of length `ℓ`. -/
@[simp]
theorem card_bitWord (ℓ : ℕ) : Fintype.card (BitWord ℓ) = 2 ^ ℓ := by
  change Fintype.card (Fin ℓ → ZMod 2) = 2 ^ ℓ
  simp [ZMod.card]

/-- The natural cardinality of `BitWord ℓ` is `2 ^ ℓ`. -/
theorem natCard_bitWord (ℓ : ℕ) : Nat.card (BitWord ℓ) = 2 ^ ℓ := by
  rw [Nat.card_eq_fintype_card, card_bitWord]

/-- Canonical `Fin ℓ`-indexed `ZMod 2`-basis of `GaloisField 2 ℓ` for `1 ≤ ℓ`, obtained by
reindexing `Module.finBasis (ZMod 2) (GaloisField 2 ℓ)` along `GaloisField.finrank`. -/
@[expose]
noncomputable def galoisFieldFinBasis {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Module.Basis (Fin ℓ) (ZMod 2) (GaloisField 2 ℓ) :=
  (Module.finBasis (ZMod 2) (GaloisField 2 ℓ)).reindex
    (finCongr (GaloisField.finrank 2 (by omega)))

/-- Definitional unfolding of `PaperLib.InformationTheory.galoisFieldFinBasis`. -/
lemma galoisFieldFinBasis_def {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    galoisFieldFinBasis hℓ =
      (Module.finBasis (ZMod 2) (GaloisField 2 ℓ)).reindex
        (finCongr (GaloisField.finrank 2 (by omega))) := rfl

/-- Evaluation of `galoisFieldFinBasis` on a basis index `i : Fin ℓ`. -/
@[simp, grind =]
theorem galoisFieldFinBasis_apply {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin ℓ) :
    galoisFieldFinBasis hℓ i =
      Module.finBasis (ZMod 2) (GaloisField 2 ℓ)
        (Fin.cast (GaloisField.finrank 2 (by omega)).symm i) := by
  rw [galoisFieldFinBasis_def, Module.Basis.reindex_apply]
  rfl

/-- Canonical `ZMod 2`-linear isomorphism between `BitWord ℓ` and `GaloisField 2 ℓ` for `1 ≤ ℓ`,
induced by `Module.finBasis (ZMod 2) (GaloisField 2 ℓ)` and `GaloisField.finrank`. -/
@[expose]
noncomputable def bitWordEquivGaloisField {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    BitWord ℓ ≃ₗ[ZMod 2] GaloisField 2 ℓ :=
  (galoisFieldFinBasis hℓ).equivFun.symm

/-- Definitional unfolding of `PaperLib.InformationTheory.bitWordEquivGaloisField`. -/
lemma bitWordEquivGaloisField_def {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    bitWordEquivGaloisField hℓ = (galoisFieldFinBasis hℓ).equivFun.symm := rfl

/-- Evaluation of `bitWordEquivGaloisField` as a linear combination of `galoisFieldFinBasis`. -/
@[simp, grind =]
theorem bitWordEquivGaloisField_apply {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : BitWord ℓ) :
    bitWordEquivGaloisField hℓ w = ∑ i : Fin ℓ, w i • galoisFieldFinBasis hℓ i :=
  (galoisFieldFinBasis hℓ).equivFun_symm_apply w

/-- Evaluation of the inverse `(bitWordEquivGaloisField hℓ).symm` via basis coordinates. -/
@[simp, grind =]
theorem bitWordEquivGaloisField_symm_apply {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : GaloisField 2 ℓ)
    (i : Fin ℓ) :
    (bitWordEquivGaloisField hℓ).symm x i = (galoisFieldFinBasis hℓ).repr x i := rfl

/-- Canonical bijection `(Σ i, Fin (len i)) ≃ Fin (∑ i, len i)` flattening dependent bit
positions across a finite index type `ι`. -/
@[expose]
noncomputable def bitWordSigmaIndexEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ) :
    (Σ i, Fin (len i)) ≃ Fin (∑ i, len i) :=
  (Fintype.truncEquivFinOfCardEq (by simp [Fintype.card_sigma])).out

/-- Definitional unfolding of `PaperLib.InformationTheory.bitWordSigmaIndexEquiv`. -/
lemma bitWordSigmaIndexEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ) :
    bitWordSigmaIndexEquiv len =
      (Fintype.truncEquivFinOfCardEq (by simp [Fintype.card_sigma])).out := rfl

/-- Canonical bijection concatenating an indexed family of binary words `∀ i, BitWord (len i)`
into a single binary word of total length `∑ i, len i`. -/
@[expose]
noncomputable def bitWordSigmaEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ) :
    (∀ i, BitWord (len i)) ≃ BitWord (∑ i, len i) :=
  (Equiv.piCurry (fun (i : ι) (_ : Fin (len i)) ↦ ZMod 2)).symm.trans
    (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (bitWordSigmaIndexEquiv len))

/-- Definitional unfolding of `PaperLib.InformationTheory.bitWordSigmaEquiv`. -/
lemma bitWordSigmaEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ) :
    bitWordSigmaEquiv len =
      (Equiv.piCurry (fun (i : ι) (_ : Fin (len i)) ↦ ZMod 2)).symm.trans
        (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (bitWordSigmaIndexEquiv len)) := rfl

/-- Coordinate evaluation of `bitWordSigmaEquiv` at the flattened position
`bitWordSigmaIndexEquiv len ⟨i, j⟩`. -/
@[simp, grind =]
theorem bitWordSigmaEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ)
    (w : ∀ i, BitWord (len i)) (i : ι) (j : Fin (len i)) :
    bitWordSigmaEquiv len w (bitWordSigmaIndexEquiv len ⟨i, j⟩) = w i j := by
  change (Equiv.piCongrLeft (fun _ ↦ ZMod 2) (bitWordSigmaIndexEquiv len))
    ((Equiv.piCurry (fun (i : ι) (_ : Fin (len i)) ↦ ZMod 2)).symm w)
    (bitWordSigmaIndexEquiv len ⟨i, j⟩) = w i j
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- Coordinate evaluation of `(bitWordSigmaEquiv len).symm` at block `i` and offset `j`. -/
@[simp, grind =]
theorem bitWordSigmaEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ)
    (z : BitWord (∑ i, len i)) (i : ι) (j : Fin (len i)) :
    (bitWordSigmaEquiv len).symm z i j = z (bitWordSigmaIndexEquiv len ⟨i, j⟩) := by
  rw [← bitWordSigmaEquiv_apply len ((bitWordSigmaEquiv len).symm z) i j,
    Equiv.apply_symm_apply]

/-- The cardinality of a dependent product of binary word spaces `∀ i, BitWord (len i)` is
`2 ^ ∑ i, len i`. -/
theorem card_pi_bitWord {ι : Type*} [Fintype ι] [DecidableEq ι] (len : ι → ℕ) :
    Fintype.card (∀ i, BitWord (len i)) = 2 ^ ∑ i, len i := by
  rw [Fintype.card_congr (bitWordSigmaEquiv len), card_bitWord]

end BitWord

/-! ### 2. MapReduce coded distributed computing schemes and task evaluation -/

/-- A MapReduce coded distributed computing scheme for `Q` output Reduce functions, `N` input
files, intermediate-value bit-length `V`, and `K` computing nodes over `GaloisField 2 V`. -/
@[ext]
structure MapReduceScheme (Q N V K : ℕ) where
  /-- Indices of input files stored and mapped by each computing node `k`. -/
  mapFiles : Fin K → Finset (Fin N)
  /-- Indices of output Reduce functions assigned to each computing node `k`. -/
  reduceFuncs : Fin K → Finset (Fin Q)
  /-- Bit-length of the broadcast shuffle message generated by each computing node `k`. -/
  msgLen : Fin K → ℕ
  /-- Shuffle encoder mapping locally computed intermediate values at node `k` to a binary
  message of length `msgLen k`. -/
  encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k)
  /-- Shuffle decoder at node `k` reconstructing all `N` intermediate values for every assigned
  Reduce function in `reduceFuncs k`. -/
  decode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
    ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k × Fin N → GaloisField 2 V)
  /-- Every input file is mapped by at least one computing node. -/
  mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ
  /-- Every output Reduce function is assigned to at least one computing node. -/
  reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ
  /-- Exact intermediate-value recovery for every intermediate value matrix `v`, node `k`,
  assigned Reduce function `q`, and input file `n`. -/
  decode_spec : ∀ (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K)
    (q : reduceFuncs k) (n : Fin N),
    decode k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) (q, n) = v q.1 n

namespace MapReduceScheme

section TaskBridge

variable {Q N V K : ℕ}

/-- Simplification of `S.decode` composed with `S.encode` on any intermediate-value array `v`. -/
@[simp]
theorem decode_encode (S : MapReduceScheme Q N V K) (v : Fin Q → Fin N → GaloisField 2 V)
    (k : Fin K) (q : S.reduceFuncs k) (n : Fin N) :
    S.decode k (fun p ↦ v p.1 p.2.1) (fun j ↦ S.encode j (fun p ↦ v p.1 p.2.1)) (q, n) =
      v q.1 n :=
  S.decode_spec v k q n

/-- Task-level MapReduce execution of scheme `S` on Map functions `g`, Reduce functions `h`, and
input files `ω`, returning node `k`'s decoded output for assigned Reduce function `q`. -/
@[expose]
def evalTask (S : MapReduceScheme Q N V K) {F B : ℕ}
    (g : Fin Q → Fin N → GaloisField 2 F → GaloisField 2 V)
    (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
    (ω : Fin N → GaloisField 2 F) (k : Fin K) (q : S.reduceFuncs k) : GaloisField 2 B :=
  h q.1 (fun n ↦
    S.decode k (fun p ↦ g p.1 p.2.1 (ω p.2.1))
      (fun j ↦ S.encode j (fun p ↦ g p.1 p.2.1 (ω p.2.1))) (q, n))

/-- Definitional unfolding of `MapReduceScheme.evalTask`. -/
lemma evalTask_def (S : MapReduceScheme Q N V K) {F B : ℕ}
    (g : Fin Q → Fin N → GaloisField 2 F → GaloisField 2 V)
    (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
    (ω : Fin N → GaloisField 2 F) (k : Fin K) (q : S.reduceFuncs k) :
    S.evalTask g h ω k q =
      h q.1 (fun n ↦
        S.decode k (fun p ↦ g p.1 p.2.1 (ω p.2.1))
          (fun j ↦ S.encode j (fun p ↦ g p.1 p.2.1 (ω p.2.1))) (q, n)) := rfl

/-- Exact task evaluation theorem: `S.evalTask g h ω k q` recovers `h q.1 (fun n ↦ g q.1 n (ω n))`
for every Map family `g`, Reduce family `h`, input file tuple `ω`, node `k`, and assigned Reduce
function `q`. -/
@[simp, grind =]
theorem evalTask_eq (S : MapReduceScheme Q N V K) {F B : ℕ}
    (g : Fin Q → Fin N → GaloisField 2 F → GaloisField 2 V)
    (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
    (ω : Fin N → GaloisField 2 F) (k : Fin K) (q : S.reduceFuncs k) :
    S.evalTask g h ω k q = h q.1 (fun n ↦ g q.1 n (ω n)) := by
  rw [evalTask_def]
  congr 1
  funext n
  exact S.decode_spec (fun q' n' ↦ g q' n' (ω n')) k q n

/-- Constructs a `MapReduceScheme Q N V K` from a universal task-level decoder `decodeTask` by
instantiating `decodeTask` at output bit-length `B = V` with coordinate projection tasks
`fun _ vec ↦ vec n` for each input file `n : Fin N`. -/
@[expose]
def ofTaskCodec
    (mapFiles : Fin K → Finset (Fin N))
    (reduceFuncs : Fin K → Finset (Fin Q))
    (msgLen : Fin K → ℕ)
    (encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k))
    (decodeTask : (F B : ℕ) → (Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B) →
      (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
      ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k → GaloisField 2 B))
    (mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ)
    (reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ)
    (decodeTask_spec : ∀ (F B : ℕ) (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
      (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K) (q : reduceFuncs k),
      decodeTask F B h k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) q =
        h q.1 (fun n ↦ v q.1 n)) :
    MapReduceScheme Q N V K where
  mapFiles := mapFiles
  reduceFuncs := reduceFuncs
  msgLen := msgLen
  encode := encode
  decode k localVals msgs p := decodeTask 0 V (fun _ vec ↦ vec p.2) k localVals msgs p.1
  mapFiles_cover := mapFiles_cover
  reduceFuncs_cover := reduceFuncs_cover
  decode_spec v k q n := decodeTask_spec 0 V (fun _ vec ↦ vec n) v k q

/-- Definitional unfolding of `MapReduceScheme.ofTaskCodec`. -/
lemma ofTaskCodec_def
    (mapFiles : Fin K → Finset (Fin N))
    (reduceFuncs : Fin K → Finset (Fin Q))
    (msgLen : Fin K → ℕ)
    (encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k))
    (decodeTask : (F B : ℕ) → (Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B) →
      (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
      ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k → GaloisField 2 B))
    (mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ)
    (reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ)
    (decodeTask_spec : ∀ (F B : ℕ) (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
      (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K) (q : reduceFuncs k),
      decodeTask F B h k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) q =
        h q.1 (fun n ↦ v q.1 n)) :
    ofTaskCodec mapFiles reduceFuncs msgLen encode decodeTask
      mapFiles_cover reduceFuncs_cover decodeTask_spec =
      { mapFiles := mapFiles
        reduceFuncs := reduceFuncs
        msgLen := msgLen
        encode := encode
        decode := fun k localVals msgs p ↦
          decodeTask 0 V (fun _ vec ↦ vec p.2) k localVals msgs p.1
        mapFiles_cover := mapFiles_cover
        reduceFuncs_cover := reduceFuncs_cover
        decode_spec := fun v k q n ↦ decodeTask_spec 0 V (fun _ vec ↦ vec n) v k q } := rfl

/-- Evaluation of `decode` on `MapReduceScheme.ofTaskCodec`. -/
@[simp, grind =]
theorem decode_ofTaskCodec
    (mapFiles : Fin K → Finset (Fin N))
    (reduceFuncs : Fin K → Finset (Fin Q))
    (msgLen : Fin K → ℕ)
    (encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k))
    (decodeTask : (F B : ℕ) → (Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B) →
      (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
      ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k → GaloisField 2 B))
    (mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ)
    (reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ)
    (decodeTask_spec : ∀ (F B : ℕ) (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
      (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K) (q : reduceFuncs k),
      decodeTask F B h k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) q =
        h q.1 (fun n ↦ v q.1 n))
    (k : Fin K) (localVals : Fin Q × mapFiles k → GaloisField 2 V)
    (msgs : (j : Fin K) → BitWord (msgLen j)) (q : reduceFuncs k) (n : Fin N) :
    (ofTaskCodec mapFiles reduceFuncs msgLen encode decodeTask
      mapFiles_cover reduceFuncs_cover decodeTask_spec).decode k localVals msgs (q, n) =
      decodeTask 0 V (fun _ vec ↦ vec n) k localVals msgs q := rfl

/-- Variant of `MapReduceScheme.ofTaskCodec` when the universal task decoder is specified only
for positive task bit-lengths `1 ≤ F` and `1 ≤ B`, assuming `1 ≤ Q` and `1 ≤ V`. -/
@[expose]
def ofTaskCodecOfPos (hQ : 1 ≤ Q) (hV : 1 ≤ V)
    (mapFiles : Fin K → Finset (Fin N))
    (reduceFuncs : Fin K → Finset (Fin Q))
    (msgLen : Fin K → ℕ)
    (encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k))
    (decodeTask : (F B : ℕ) → (Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B) →
      (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
      ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k → GaloisField 2 B))
    (mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ)
    (reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ)
    (decodeTask_spec : ∀ (F B : ℕ), 1 ≤ F → 1 ≤ B →
      ∀ (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
        (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K) (q : reduceFuncs k),
        decodeTask F B h k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) q =
          h q.1 (fun n ↦ v q.1 n)) :
    MapReduceScheme Q N V K where
  mapFiles := mapFiles
  reduceFuncs := reduceFuncs
  msgLen := msgLen
  encode := encode
  decode k localVals msgs p :=
    decodeTask (Q * V) V (fun _ vec ↦ vec p.2) k localVals msgs p.1
  mapFiles_cover := mapFiles_cover
  reduceFuncs_cover := reduceFuncs_cover
  decode_spec v k q n :=
    decodeTask_spec (Q * V) V
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      hV (fun _ vec ↦ vec n) v k q

/-- Definitional unfolding of `MapReduceScheme.ofTaskCodecOfPos`. -/
lemma ofTaskCodecOfPos_def (hQ : 1 ≤ Q) (hV : 1 ≤ V)
    (mapFiles : Fin K → Finset (Fin N))
    (reduceFuncs : Fin K → Finset (Fin Q))
    (msgLen : Fin K → ℕ)
    (encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k))
    (decodeTask : (F B : ℕ) → (Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B) →
      (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
      ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k → GaloisField 2 B))
    (mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ)
    (reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ)
    (decodeTask_spec : ∀ (F B : ℕ), 1 ≤ F → 1 ≤ B →
      ∀ (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
        (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K) (q : reduceFuncs k),
        decodeTask F B h k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) q =
          h q.1 (fun n ↦ v q.1 n)) :
    ofTaskCodecOfPos hQ hV mapFiles reduceFuncs msgLen encode decodeTask
      mapFiles_cover reduceFuncs_cover decodeTask_spec =
      { mapFiles := mapFiles
        reduceFuncs := reduceFuncs
        msgLen := msgLen
        encode := encode
        decode := fun k localVals msgs p ↦
          decodeTask (Q * V) V (fun _ vec ↦ vec p.2) k localVals msgs p.1
        mapFiles_cover := mapFiles_cover
        reduceFuncs_cover := reduceFuncs_cover
        decode_spec := fun v k q n ↦
          decodeTask_spec (Q * V) V
            (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
            hV (fun _ vec ↦ vec n) v k q } := rfl

/-- Evaluation of `decode` on `MapReduceScheme.ofTaskCodecOfPos`. -/
@[simp, grind =]
theorem decode_ofTaskCodecOfPos (hQ : 1 ≤ Q) (hV : 1 ≤ V)
    (mapFiles : Fin K → Finset (Fin N))
    (reduceFuncs : Fin K → Finset (Fin Q))
    (msgLen : Fin K → ℕ)
    (encode : (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) → BitWord (msgLen k))
    (decodeTask : (F B : ℕ) → (Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B) →
      (k : Fin K) → (Fin Q × mapFiles k → GaloisField 2 V) →
      ((j : Fin K) → BitWord (msgLen j)) → (reduceFuncs k → GaloisField 2 B))
    (mapFiles_cover : Finset.univ.biUnion mapFiles = Finset.univ)
    (reduceFuncs_cover : Finset.univ.biUnion reduceFuncs = Finset.univ)
    (decodeTask_spec : ∀ (F B : ℕ), 1 ≤ F → 1 ≤ B →
      ∀ (h : Fin Q → (Fin N → GaloisField 2 V) → GaloisField 2 B)
        (v : Fin Q → Fin N → GaloisField 2 V) (k : Fin K) (q : reduceFuncs k),
        decodeTask F B h k (fun p ↦ v p.1 p.2.1) (fun j ↦ encode j (fun p ↦ v p.1 p.2.1)) q =
          h q.1 (fun n ↦ v q.1 n))
    (k : Fin K) (localVals : Fin Q × mapFiles k → GaloisField 2 V)
    (msgs : (j : Fin K) → BitWord (msgLen j)) (q : reduceFuncs k) (n : Fin N) :
    (ofTaskCodecOfPos hQ hV mapFiles reduceFuncs msgLen encode decodeTask
      mapFiles_cover reduceFuncs_cover decodeTask_spec).decode k localVals msgs (q, n) =
      decodeTask (Q * V) V (fun _ vec ↦ vec n) k localVals msgs q := rfl

end TaskBridge

/-! ### 3. Storage, computation, communication, and execution-time metrics -/

section Metrics

variable {Q N V K : ℕ}

/-- Total number of file copies stored across all `K` computing nodes:
`∑ k : Fin K, (S.mapFiles k).card`. -/
@[expose]
def totalStorage (S : MapReduceScheme Q N V K) : ℕ :=
  ∑ k : Fin K, (S.mapFiles k).card

/-- Definitional unfolding of `MapReduceScheme.totalStorage`. -/
lemma totalStorage_def (S : MapReduceScheme Q N V K) :
    S.totalStorage = ∑ k : Fin K, (S.mapFiles k).card := rfl

/-- Total storage vanishes when there are `0` computing nodes. -/
@[simp, grind =]
theorem totalStorage_zero_nodes (S : MapReduceScheme Q N V 0) : S.totalStorage = 0 := by
  simp [totalStorage_def]

/-- File-coverage lower bound: the total number of stored file copies is at least the number `N`
of input files. -/
theorem totalStorage_ge_of_cover (S : MapReduceScheme Q N V K) : N ≤ S.totalStorage := by
  calc
    N = (Finset.univ : Finset (Fin N)).card := (Fintype.card_fin N).symm
    _ = (Finset.univ.biUnion S.mapFiles).card := by rw [S.mapFiles_cover]
    _ ≤ ∑ k : Fin K, (S.mapFiles k).card := Finset.card_biUnion_le
    _ = S.totalStorage := (totalStorage_def S).symm

/-- Peak computation load of `S`, defined as `(max_k |M_k|) / N`. -/
@[expose]
noncomputable def peakCompLoad (S : MapReduceScheme Q N V K) : ℝ :=
  ((Finset.univ.sup fun k ↦ (S.mapFiles k).card : ℕ) : ℝ) / (N : ℝ)

/-- Definitional unfolding of `MapReduceScheme.peakCompLoad`. -/
lemma peakCompLoad_def (S : MapReduceScheme Q N V K) :
    S.peakCompLoad = ((Finset.univ.sup fun k ↦ (S.mapFiles k).card : ℕ) : ℝ) / (N : ℝ) := rfl

/-- Peak computation load vanishes by totalized division when `N = 0`. -/
@[simp, grind =]
theorem peakCompLoad_zero_files (S : MapReduceScheme Q 0 V K) : S.peakCompLoad = 0 := by
  simp [peakCompLoad_def]

/-- Peak computation load is nonnegative. -/
theorem peakCompLoad_nonneg (S : MapReduceScheme Q N V K) : 0 ≤ S.peakCompLoad := by
  rw [peakCompLoad_def]
  positivity

/-- Peak computation load is at most `1`. -/
theorem peakCompLoad_le_one (S : MapReduceScheme Q N V K) : S.peakCompLoad ≤ 1 := by
  rw [peakCompLoad_def]
  by_cases hN : N = 0
  · subst hN
    simp
  · have hsup : Finset.univ.sup (fun k ↦ (S.mapFiles k).card) ≤ N :=
      Finset.sup_le fun k _ ↦
        (Finset.card_le_univ (S.mapFiles k)).trans (Fintype.card_fin N).le
    have hsup_real : ((Finset.univ.sup fun k ↦ (S.mapFiles k).card : ℕ) : ℝ) ≤ N := by
      exact_mod_cast hsup
    exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr hsup_real

/-- For any nonempty subset `A` of computing nodes, the average normalized computation load over
`A` is at most `S.peakCompLoad`. -/
theorem div_le_peakCompLoad_of_subset (S : MapReduceScheme Q N V K)
    {A : Finset (Fin K)} (hA : A.Nonempty) :
    (∑ k ∈ A, (S.mapFiles k).card : ℝ) / ((A.card : ℝ) * (N : ℝ)) ≤ S.peakCompLoad := by
  rw [peakCompLoad_def]
  by_cases hN : N = 0
  · subst hN
    simp
  · have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsum_nat :
        ∑ k ∈ A, (S.mapFiles k).card ≤
          A.card * Finset.univ.sup (fun k ↦ (S.mapFiles k).card) := by
      calc
        ∑ k ∈ A, (S.mapFiles k).card ≤
            ∑ _k ∈ A, Finset.univ.sup (fun k ↦ (S.mapFiles k).card) :=
          Finset.sum_le_sum fun k _ ↦
            Finset.le_sup (f := fun k ↦ (S.mapFiles k).card) (Finset.mem_univ k)
        _ = A.card * Finset.univ.sup (fun k ↦ (S.mapFiles k).card) := by
          simp
    have hsum_real :
        (∑ k ∈ A, (S.mapFiles k).card : ℝ) ≤
          (A.card : ℝ) * ((Finset.univ.sup fun k ↦ (S.mapFiles k).card : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [div_le_div_iff₀ (mul_pos hA_pos hN_pos) hN_pos]
    nlinarith

/-- Total number of bits communicated across all `K` computing nodes during the Shuffle phase:
`∑ k : Fin K, S.msgLen k`. -/
@[expose]
def totalCommBits (S : MapReduceScheme Q N V K) : ℕ :=
  ∑ k : Fin K, S.msgLen k

/-- Definitional unfolding of `MapReduceScheme.totalCommBits`. -/
lemma totalCommBits_def (S : MapReduceScheme Q N V K) :
    S.totalCommBits = ∑ k : Fin K, S.msgLen k := rfl

/-- Total communicated bits vanish when there are `0` computing nodes. -/
@[simp, grind =]
theorem totalCommBits_zero_nodes (S : MapReduceScheme Q N V 0) : S.totalCommBits = 0 := by
  simp [totalCommBits_def]

/-- Normalized communication load of `S`, defined as `(∑_k ℓ_k) / (N * Q * V)`. -/
@[expose]
noncomputable def commLoad (S : MapReduceScheme Q N V K) : ℝ :=
  (S.totalCommBits : ℝ) / ((N : ℝ) * (Q : ℝ) * (V : ℝ))

/-- Definitional unfolding of `MapReduceScheme.commLoad`. -/
lemma commLoad_def (S : MapReduceScheme Q N V K) :
    S.commLoad = (S.totalCommBits : ℝ) / ((N : ℝ) * (Q : ℝ) * (V : ℝ)) := rfl

/-- Normalized communication load vanishes when there are `0` computing nodes. -/
@[simp, grind =]
theorem commLoad_zero_nodes (S : MapReduceScheme Q N V 0) : S.commLoad = 0 := by
  simp [commLoad_def]

/-- Normalized communication load vanishes by totalized division when `N = 0`. -/
@[simp, grind =]
theorem commLoad_zero_files (S : MapReduceScheme Q 0 V K) : S.commLoad = 0 := by
  simp [commLoad_def]

/-- Normalized communication load is nonnegative. -/
theorem commLoad_nonneg (S : MapReduceScheme Q N V K) : 0 ≤ S.commLoad := by
  rw [commLoad_def]
  positivity

/-- Maximum Reduce load across all `K` computing nodes: `max_k |W_k|`. -/
@[expose]
def maxReduceLoad (S : MapReduceScheme Q N V K) : ℕ :=
  Finset.univ.sup fun k ↦ (S.reduceFuncs k).card

/-- Definitional unfolding of `MapReduceScheme.maxReduceLoad`. -/
lemma maxReduceLoad_def (S : MapReduceScheme Q N V K) :
    S.maxReduceLoad = Finset.univ.sup fun k ↦ (S.reduceFuncs k).card := rfl

/-- Maximum Reduce load vanishes when there are `0` computing nodes. -/
@[simp, grind =]
theorem maxReduceLoad_zero_nodes (S : MapReduceScheme Q N V 0) : S.maxReduceLoad = 0 := by
  simp [maxReduceLoad_def]

/-- Each node's Reduce load is at most `S.maxReduceLoad`. -/
theorem card_reduceFuncs_le_maxReduceLoad (S : MapReduceScheme Q N V K) (k : Fin K) :
    (S.reduceFuncs k).card ≤ S.maxReduceLoad :=
  Finset.le_sup (f := fun j ↦ (S.reduceFuncs j).card) (Finset.mem_univ k)

/-- Reduce-coverage lower bound: the total number of assigned Reduce function copies across all
nodes is at least `Q`. -/
theorem totalReduceFuncs_ge_of_cover (S : MapReduceScheme Q N V K) :
    Q ≤ ∑ k : Fin K, (S.reduceFuncs k).card := by
  calc
    Q = (Finset.univ : Finset (Fin Q)).card := (Fintype.card_fin Q).symm
    _ = (Finset.univ.biUnion S.reduceFuncs).card := by rw [S.reduceFuncs_cover]
    _ ≤ ∑ k : Fin K, (S.reduceFuncs k).card := Finset.card_biUnion_le

/-- Maximum Reduce load is at most the total number `Q` of output functions. -/
theorem maxReduceLoad_le (S : MapReduceScheme Q N V K) : S.maxReduceLoad ≤ Q := by
  rw [maxReduceLoad_def]
  exact Finset.sup_le fun k _ ↦
    (Finset.card_le_univ (S.reduceFuncs k)).trans (Fintype.card_fin Q).le

/-- Total execution time of `S` under linear phase weights `c_m`, `c_s`, `c_r`:
`c_m * S.peakCompLoad + c_s * S.commLoad + c_r * (S.maxReduceLoad : ℝ)`. -/
@[expose]
noncomputable def execTime (S : MapReduceScheme Q N V K) (c_m c_s c_r : ℝ) : ℝ :=
  c_m * S.peakCompLoad + c_s * S.commLoad + c_r * (S.maxReduceLoad : ℝ)

/-- Definitional unfolding of `MapReduceScheme.execTime`. -/
lemma execTime_def (S : MapReduceScheme Q N V K) (c_m c_s c_r : ℝ) :
    S.execTime c_m c_s c_r =
      c_m * S.peakCompLoad + c_s * S.commLoad + c_r * (S.maxReduceLoad : ℝ) := rfl

/-- Execution time vanishes when all phase weights are zero. -/
@[simp, grind =]
theorem execTime_zero (S : MapReduceScheme Q N V K) : S.execTime 0 0 0 = 0 := by
  simp [execTime_def]

/-- Execution time is nonnegative whenever the phase weights `c_m`, `c_s`, `c_r` are
nonnegative. -/
theorem execTime_nonneg (S : MapReduceScheme Q N V K) {c_m c_s c_r : ℝ}
    (hcm : 0 ≤ c_m) (hcs : 0 ≤ c_s) (hcr : 0 ≤ c_r) :
    0 ≤ S.execTime c_m c_s c_r := by
  rw [execTime_def]
  have hp : 0 ≤ S.peakCompLoad := S.peakCompLoad_nonneg
  have hl : 0 ≤ S.commLoad := S.commLoad_nonneg
  positivity

end Metrics

/-! ### 4. Canonical benchmark schemes and coded multicast gain -/

section Examples

/-- Full-replication MapReduce scheme on `k₀ + 1` nodes: every node stores all `N` files,
node `0` computes all `Q` Reduce functions locally, and zero shuffle bits are transmitted. -/
@[expose]
def replicateAll (Q N V k₀ : ℕ) : MapReduceScheme Q N V (k₀ + 1) where
  mapFiles _ := Finset.univ
  reduceFuncs := Fin.cases Finset.univ (fun _ ↦ ∅)
  msgLen _ := 0
  encode _ _ := 0
  decode _ localVals _ p := localVals (p.1.1, ⟨p.2, Finset.mem_univ p.2⟩)
  mapFiles_cover := by
    ext n
    simp
  reduceFuncs_cover := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨0, Finset.mem_univ q⟩
  decode_spec _ _ _ _ := rfl

/-- Definitional unfolding of `MapReduceScheme.replicateAll`. -/
lemma replicateAll_def (Q N V k₀ : ℕ) :
    replicateAll Q N V k₀ =
      { mapFiles := fun _ ↦ (Finset.univ : Finset (Fin N))
        reduceFuncs := Fin.cases (motive := fun _ ↦ Finset (Fin Q)) Finset.univ (fun _ ↦ ∅)
        msgLen := fun _ ↦ 0
        encode := fun _ _ ↦ 0
        decode := fun _ localVals _ p ↦ localVals (p.1.1, ⟨p.2, Finset.mem_univ p.2⟩)
        mapFiles_cover := (replicateAll Q N V k₀).mapFiles_cover
        reduceFuncs_cover := (replicateAll Q N V k₀).reduceFuncs_cover
        decode_spec := (replicateAll Q N V k₀).decode_spec } := rfl

/-- `replicateAll` communicates zero bits in the Shuffle phase. -/
@[simp, grind =]
theorem totalCommBits_replicateAll (Q N V k₀ : ℕ) :
    (replicateAll Q N V k₀).totalCommBits = 0 := by
  simp [totalCommBits_def, replicateAll]

/-- `replicateAll` has normalized communication load `0`. -/
@[simp, grind =]
theorem commLoad_replicateAll (Q N V k₀ : ℕ) :
    (replicateAll Q N V k₀).commLoad = 0 := by
  simp [commLoad_def]

/-- `replicateAll` stores `(k₀ + 1) * N` total file copies. -/
@[simp, grind =]
theorem totalStorage_replicateAll (Q N V k₀ : ℕ) :
    (replicateAll Q N V k₀).totalStorage = (k₀ + 1) * N := by
  simp [totalStorage_def, replicateAll]

/-- Bit-level serialization of an `ι`-indexed tuple of `GaloisField 2 V` symbols (`1 ≤ V`) into a
single binary word of length `Fintype.card ι * V`. -/
@[expose]
noncomputable def packFieldTuple {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ}
    (hV : 1 ≤ V) (f : ι → GaloisField 2 V) : BitWord (Fintype.card ι * V) :=
  Equiv.cast (congrArg BitWord (by simp))
    (bitWordSigmaEquiv (fun _ : ι ↦ V) (fun i ↦ (bitWordEquivGaloisField hV).symm (f i)))

/-- Definitional unfolding of `MapReduceScheme.packFieldTuple`. -/
lemma packFieldTuple_def {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ}
    (hV : 1 ≤ V) (f : ι → GaloisField 2 V) :
    packFieldTuple hV f =
      Equiv.cast (congrArg BitWord (by simp))
        (bitWordSigmaEquiv (fun _ : ι ↦ V)
          (fun i ↦ (bitWordEquivGaloisField hV).symm (f i))) := rfl

/-- Inverse deserialization recovering an `ι`-indexed tuple of `GaloisField 2 V` symbols from a
binary word of length `Fintype.card ι * V`. -/
@[expose]
noncomputable def unpackFieldTuple {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ}
    (hV : 1 ≤ V) (w : BitWord (Fintype.card ι * V)) : ι → GaloisField 2 V :=
  fun i ↦
    bitWordEquivGaloisField hV
      ((bitWordSigmaEquiv (fun _ : ι ↦ V)).symm
        ((Equiv.cast (congrArg BitWord (by simp))).symm w) i)

/-- Definitional unfolding of `MapReduceScheme.unpackFieldTuple`. -/
lemma unpackFieldTuple_def {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ}
    (hV : 1 ≤ V) (w : BitWord (Fintype.card ι * V)) :
    unpackFieldTuple hV w =
      fun i ↦
        bitWordEquivGaloisField hV
          ((bitWordSigmaEquiv (fun _ : ι ↦ V)).symm
            ((Equiv.cast (congrArg BitWord (by simp))).symm w) i) := rfl

/-- Deserialization is a left inverse to serialization on `ι → GaloisField 2 V`. -/
@[simp, grind =]
theorem unpackFieldTuple_packFieldTuple {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ}
    (hV : 1 ≤ V) (f : ι → GaloisField 2 V) :
    unpackFieldTuple hV (packFieldTuple hV f) = f := by
  funext i
  rw [unpackFieldTuple_def, packFieldTuple_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Modular uncoded MapReduce scheme on `k₀ + 1` nodes with intermediate bit-length `v₀ + 1`:
file `n` and Reduce function `q` are assigned to nodes `n mod (k₀ + 1)` and `q mod (k₀ + 1)`,
and each node broadcasts all `Q` intermediate values of its stored files uncoded. -/
@[expose]
noncomputable def uncodedPartition (Q N v₀ k₀ : ℕ) : MapReduceScheme Q N (v₀ + 1) (k₀ + 1) where
  mapFiles k := Finset.univ.filter (fun n : Fin N ↦ n.1 % (k₀ + 1) = k.1)
  reduceFuncs k := Finset.univ.filter (fun q : Fin Q ↦ q.1 % (k₀ + 1) = k.1)
  msgLen k := Fintype.card (Fin Q × (Finset.univ.filter (fun n : Fin N ↦ n.1 % (k₀ + 1) = k.1))) *
    (v₀ + 1)
  encode _ localVals := packFieldTuple (Nat.succ_pos v₀) localVals
  decode _ _ msgs p :=
    let j : Fin (k₀ + 1) := ⟨p.2.1 % (k₀ + 1), Nat.mod_lt p.2.1 (Nat.succ_pos k₀)⟩
    unpackFieldTuple (Nat.succ_pos v₀) (msgs j)
      (p.1.1, ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, rfl⟩⟩)
  mapFiles_cover := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨⟨n.1 % (k₀ + 1), Nat.mod_lt n.1 (Nat.succ_pos k₀)⟩, rfl⟩
  reduceFuncs_cover := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨⟨q.1 % (k₀ + 1), Nat.mod_lt q.1 (Nat.succ_pos k₀)⟩, rfl⟩
  decode_spec v _ q n := by
    dsimp only
    rw [unpackFieldTuple_packFieldTuple]

/-- Definitional unfolding of `MapReduceScheme.uncodedPartition`. -/
lemma uncodedPartition_def (Q N v₀ k₀ : ℕ) :
    uncodedPartition Q N v₀ k₀ =
      { mapFiles := fun k ↦ Finset.univ.filter (fun n : Fin N ↦ n.1 % (k₀ + 1) = k.1)
        reduceFuncs := fun k ↦ Finset.univ.filter (fun q : Fin Q ↦ q.1 % (k₀ + 1) = k.1)
        msgLen := fun k ↦
          Fintype.card (Fin Q × (Finset.univ.filter (fun n : Fin N ↦ n.1 % (k₀ + 1) = k.1))) *
            (v₀ + 1)
        encode := fun _ localVals ↦ packFieldTuple (Nat.succ_pos v₀) localVals
        decode := fun _ _ msgs p ↦
          let j : Fin (k₀ + 1) := ⟨p.2.1 % (k₀ + 1), Nat.mod_lt p.2.1 (Nat.succ_pos k₀)⟩
          unpackFieldTuple (Nat.succ_pos v₀) (msgs j)
            (p.1.1, ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, rfl⟩⟩)
        mapFiles_cover := (uncodedPartition Q N v₀ k₀).mapFiles_cover
        reduceFuncs_cover := (uncodedPartition Q N v₀ k₀).reduceFuncs_cover
        decode_spec := (uncodedPartition Q N v₀ k₀).decode_spec } := rfl

/-- `uncodedPartition` partitions the `N` files disjointly across nodes, achieving minimum
possible total storage `N`. -/
@[simp, grind =]
theorem totalStorage_uncodedPartition (Q N v₀ k₀ : ℕ) :
    (uncodedPartition Q N v₀ k₀).totalStorage = N := by
  rw [totalStorage_def]
  change ∑ k : Fin (k₀ + 1), (Finset.univ.filter (fun n : Fin N ↦ n.1 % (k₀ + 1) = k.1)).card = N
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hsingle : ∀ n : Fin N,
      (∑ k : Fin (k₀ + 1), if n.1 % (k₀ + 1) = k.1 then 1 else 0) = 1 := by
    intro n
    let j : Fin (k₀ + 1) := ⟨n.1 % (k₀ + 1), Nat.mod_lt n.1 (Nat.succ_pos k₀)⟩
    have hcongr : ∀ k : Fin (k₀ + 1),
        (if n.1 % (k₀ + 1) = k.1 then 1 else 0) = (if j = k then 1 else 0) := by
      intro k
      have hk : n.1 % (k₀ + 1) = k.1 ↔ j = k := by
        simp [j, Fin.ext_iff]
      simp [hk]
    simp_rw [hcongr]
    simp
  simp [hsingle]

/-- `uncodedPartition` communicates `Q * N * (v₀ + 1)` bits in total. -/
@[simp, grind =]
theorem totalCommBits_uncodedPartition (Q N v₀ k₀ : ℕ) :
    (uncodedPartition Q N v₀ k₀).totalCommBits = Q * N * (v₀ + 1) := by
  have hst := totalStorage_uncodedPartition Q N v₀ k₀
  rw [totalStorage_def] at hst
  rw [totalCommBits_def]
  change ∑ k : Fin (k₀ + 1),
    Fintype.card (Fin Q × (uncodedPartition Q N v₀ k₀).mapFiles k) * (v₀ + 1) =
    Q * N * (v₀ + 1)
  simp_rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hst]

/-- Maps a `GaloisField 2 2` intermediate value to its 2-bit coordinate representation. -/
@[expose]
noncomputable def triadToBits (x : GaloisField 2 2) : BitWord 2 :=
  (bitWordEquivGaloisField (by decide : 1 ≤ 2)).symm x

/-- Definitional unfolding of `MapReduceScheme.triadToBits`. -/
lemma triadToBits_def (x : GaloisField 2 2) :
    triadToBits x = (bitWordEquivGaloisField (by decide : 1 ≤ 2)).symm x := rfl

/-- Maps a 2-bit word back to `GaloisField 2 2`. -/
@[expose]
noncomputable def triadOfBits (w : BitWord 2) : GaloisField 2 2 :=
  bitWordEquivGaloisField (by decide : 1 ≤ 2) w

/-- Definitional unfolding of `MapReduceScheme.triadOfBits`. -/
lemma triadOfBits_def (w : BitWord 2) :
    triadOfBits w = bitWordEquivGaloisField (by decide : 1 ≤ 2) w := rfl

/-- Left-inverse cancellation of `triadOfBits` and `triadToBits`. -/
@[simp, grind =]
theorem triadOfBits_triadToBits (x : GaloisField 2 2) :
    triadOfBits (triadToBits x) = x := by
  rw [triadOfBits_def, triadToBits_def, LinearEquiv.apply_symm_apply]

/-- Shuffle encoder for the 3-node coded MapReduce scheme `codedTriad`: each node broadcasts the
binary XOR of two complementary intermediate-value bits. -/
@[expose]
noncomputable def codedTriadEncode (k : Fin 3)
    (localVals : Fin 3 × (Finset.univ.erase k) → GaloisField 2 2) : BitWord 1 :=
  match k with
  | ⟨0, _⟩ =>
      fun _ ↦
        triadToBits (localVals (1, ⟨1, by simp⟩)) 0 +
          triadToBits (localVals (2, ⟨2, by simp⟩)) 0
  | ⟨1, _⟩ =>
      fun _ ↦
        triadToBits (localVals (0, ⟨0, by simp⟩)) 0 +
          triadToBits (localVals (2, ⟨2, by simp⟩)) 1
  | ⟨2, _⟩ =>
      fun _ ↦
        triadToBits (localVals (0, ⟨0, by simp⟩)) 1 +
          triadToBits (localVals (1, ⟨1, by simp⟩)) 1

/-- Definitional unfolding of `MapReduceScheme.codedTriadEncode`. -/
lemma codedTriadEncode_def (k : Fin 3)
    (localVals : Fin 3 × (Finset.univ.erase k) → GaloisField 2 2) :
    codedTriadEncode k localVals =
      match k with
      | ⟨0, _⟩ =>
          fun _ ↦
            triadToBits (localVals (1, ⟨1, by simp⟩)) 0 +
              triadToBits (localVals (2, ⟨2, by simp⟩)) 0
      | ⟨1, _⟩ =>
          fun _ ↦
            triadToBits (localVals (0, ⟨0, by simp⟩)) 0 +
              triadToBits (localVals (2, ⟨2, by simp⟩)) 1
      | ⟨2, _⟩ =>
          fun _ ↦
            triadToBits (localVals (0, ⟨0, by simp⟩)) 1 +
              triadToBits (localVals (1, ⟨1, by simp⟩)) 1 := rfl

/-- Shuffle decoder for the 3-node coded MapReduce scheme `codedTriad`: locally mapped files are
read directly, while the missing intermediate value is recovered by subtracting known bits from
the two received coded broadcasts. -/
@[expose]
noncomputable def codedTriadDecode (k : Fin 3)
    (localVals : Fin 3 × (Finset.univ.erase k) → GaloisField 2 2)
    (msgs : (j : Fin 3) → BitWord 1) (p : ({k} : Finset (Fin 3)) × Fin 3) :
    GaloisField 2 2 :=
  if hn : p.2 ∈ Finset.univ.erase k then
    localVals (p.1.1, ⟨p.2, hn⟩)
  else
    match k with
    | ⟨0, _⟩ =>
        triadOfBits fun i ↦
          if i = 0 then msgs 1 0 - triadToBits (localVals (2, ⟨2, by simp⟩)) 1
          else msgs 2 0 - triadToBits (localVals (1, ⟨1, by simp⟩)) 1
    | ⟨1, _⟩ =>
        triadOfBits fun i ↦
          if i = 0 then msgs 0 0 - triadToBits (localVals (2, ⟨2, by simp⟩)) 0
          else msgs 2 0 - triadToBits (localVals (0, ⟨0, by simp⟩)) 1
    | ⟨2, _⟩ =>
        triadOfBits fun i ↦
          if i = 0 then msgs 0 0 - triadToBits (localVals (1, ⟨1, by simp⟩)) 0
          else msgs 1 0 - triadToBits (localVals (0, ⟨0, by simp⟩)) 0

/-- Definitional unfolding of `MapReduceScheme.codedTriadDecode`. -/
lemma codedTriadDecode_def (k : Fin 3)
    (localVals : Fin 3 × (Finset.univ.erase k) → GaloisField 2 2)
    (msgs : (j : Fin 3) → BitWord 1) (p : ({k} : Finset (Fin 3)) × Fin 3) :
    codedTriadDecode k localVals msgs p =
      if hn : p.2 ∈ Finset.univ.erase k then
        localVals (p.1.1, ⟨p.2, hn⟩)
      else
        match k with
        | ⟨0, _⟩ =>
            triadOfBits fun i ↦
              if i = 0 then msgs 1 0 - triadToBits (localVals (2, ⟨2, by simp⟩)) 1
              else msgs 2 0 - triadToBits (localVals (1, ⟨1, by simp⟩)) 1
        | ⟨1, _⟩ =>
            triadOfBits fun i ↦
              if i = 0 then msgs 0 0 - triadToBits (localVals (2, ⟨2, by simp⟩)) 0
              else msgs 2 0 - triadToBits (localVals (0, ⟨0, by simp⟩)) 1
        | ⟨2, _⟩ =>
            triadOfBits fun i ↦
              if i = 0 then msgs 0 0 - triadToBits (localVals (1, ⟨1, by simp⟩)) 0
              else msgs 1 0 - triadToBits (localVals (0, ⟨0, by simp⟩)) 0 := rfl

/-- Canonical 3-node coded MapReduce scheme (`Q = 3`, `N = 3`, `V = 2`, `K = 3`) with file
replication factor `r = 2`: each node stores `2` files, computes `1` Reduce function, and
broadcasts `1` XOR-coded bit across two intermediate values, achieving communication load `1 / 6`.
-/
@[expose]
noncomputable def codedTriad : MapReduceScheme 3 3 2 3 where
  mapFiles k := Finset.univ.erase k
  reduceFuncs k := {k}
  msgLen _ := 1
  encode := codedTriadEncode
  decode := codedTriadDecode
  mapFiles_cover := by decide
  reduceFuncs_cover := by decide
  decode_spec v k q n := by
    dsimp only [codedTriadDecode]
    by_cases hn : n ∈ Finset.univ.erase k
    · simp [hn]
    · have hnk : n = k := by
        simpa [Finset.mem_erase] using hn
      have hqk : q.1 = k := Finset.mem_singleton.mp q.2
      rw [dite_eq_right hn]
      subst n
      fin_cases k
      · have hw :
            (fun i : Fin 2 ↦
              if i = 0 then
                codedTriadEncode 1 (fun p ↦ v p.1 p.2.1) 0 - triadToBits (v 2 2) 1
              else codedTriadEncode 2 (fun p ↦ v p.1 p.2.1) 0 - triadToBits (v 1 1) 1) =
              triadToBits (v q.1 0) := by
          ext i
          fin_cases i <;> simp [codedTriadEncode, hqk]
        dsimp only
        rw [hw, triadOfBits_triadToBits]
        rfl
      · have hw :
            (fun i : Fin 2 ↦
              if i = 0 then
                codedTriadEncode 0 (fun p ↦ v p.1 p.2.1) 0 - triadToBits (v 2 2) 0
              else codedTriadEncode 2 (fun p ↦ v p.1 p.2.1) 0 - triadToBits (v 0 0) 1) =
              triadToBits (v q.1 1) := by
          ext i
          fin_cases i <;> simp [codedTriadEncode, hqk]
        dsimp only
        rw [hw, triadOfBits_triadToBits]
        rfl
      · have hw :
            (fun i : Fin 2 ↦
              if i = 0 then
                codedTriadEncode 0 (fun p ↦ v p.1 p.2.1) 0 - triadToBits (v 1 1) 0
              else codedTriadEncode 1 (fun p ↦ v p.1 p.2.1) 0 - triadToBits (v 0 0) 0) =
              triadToBits (v q.1 2) := by
          ext i
          fin_cases i <;> simp [codedTriadEncode, hqk]
        dsimp only
        rw [hw, triadOfBits_triadToBits]
        rfl

/-- Definitional unfolding of `MapReduceScheme.codedTriad`. -/
lemma codedTriad_def :
    codedTriad =
      { mapFiles := fun k ↦ Finset.univ.erase k
        reduceFuncs := fun k ↦ {k}
        msgLen := fun _ ↦ 1
        encode := codedTriadEncode
        decode := codedTriadDecode
        mapFiles_cover := codedTriad.mapFiles_cover
        reduceFuncs_cover := codedTriad.reduceFuncs_cover
        decode_spec := codedTriad.decode_spec } := rfl

/-- Total storage of `codedTriad` is `6` file copies (`2` files at each of the `3` nodes). -/
@[simp, grind =]
theorem totalStorage_codedTriad : codedTriad.totalStorage = 6 := by
  rw [totalStorage_def]
  simp [codedTriad]

/-- Peak computation load of `codedTriad` is `2 / 3`. -/
@[simp, grind =]
theorem peakCompLoad_codedTriad : codedTriad.peakCompLoad = 2 / 3 := by
  rw [peakCompLoad_def]
  have hcard : ∀ k : Fin 3, (codedTriad.mapFiles k).card = 2 := fun k ↦ by simp [codedTriad]
  have hsup : (Finset.univ.sup fun k : Fin 3 ↦ (codedTriad.mapFiles k).card) = 2 := by
    simp only [hcard]
    decide
  rw [hsup]
  norm_num

/-- Total communicated bits of `codedTriad` is `3` (`1` coded bit per node). -/
@[simp, grind =]
theorem totalCommBits_codedTriad : codedTriad.totalCommBits = 3 := by
  rw [totalCommBits_def]
  simp [codedTriad]

/-- Normalized communication load of `codedTriad` is `1 / 6`. -/
@[simp, grind =]
theorem commLoad_codedTriad : codedTriad.commLoad = 1 / 6 := by
  rw [commLoad_def, totalCommBits_codedTriad]
  norm_num

/-- Maximum Reduce load of `codedTriad` is `1`. -/
@[simp, grind =]
theorem maxReduceLoad_codedTriad : codedTriad.maxReduceLoad = 1 := by
  have hcard : ∀ k : Fin 3, (codedTriad.reduceFuncs k).card = 1 := fun k ↦ by simp [codedTriad]
  rw [maxReduceLoad_def]
  simp only [hcard]
  decide

/-- Execution time of `codedTriad` is `(2 / 3) * c_m + (1 / 6) * c_s + c_r`. -/
@[simp, grind =]
theorem execTime_codedTriad (c_m c_s c_r : ℝ) :
    codedTriad.execTime c_m c_s c_r = c_m * (2 / 3) + c_s * (1 / 6) + c_r := by
  rw [execTime_def, peakCompLoad_codedTriad, commLoad_codedTriad, maxReduceLoad_codedTriad]
  ring

end Examples

end MapReduceScheme

end PaperLib.InformationTheory
