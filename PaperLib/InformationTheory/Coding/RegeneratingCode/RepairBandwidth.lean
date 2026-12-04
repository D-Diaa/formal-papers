module

public import PaperLib.InformationTheory.Coding.RegeneratingCode.Basic
public import Mathlib.Algebra.Field.Rat

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Node-Repair Schemes, Cut-Set Lower Bounds, and Optimal Access

Formalizes exact single-node repair schemes, repair bandwidth $\beta_i^*(\mathcal{C}, R)$ and
$\beta(\mathcal{C})$, repair access $\omega_i^*(\mathcal{C}, R)$ and $\omega(\mathcal{C})$, the
Dimakis--Godfrey--Wu--Wainwright--Ramchandran exact-repair lower bound
$\omega_i^*(\mathcal{C}, R) \ge \beta_i^*(\mathcal{C}, R) \ge \frac{|R| l}{|R| + 1 - k}$ for
$(n, k, l)$ MDS array codes ($1 \le k \le |R|$, $|F| \ge 2$), coordinate-determination upper
bounds, optimal-repair and optimal-access MDS array codes, systematic optimal access, and
$(s, s + k - 1)$-group optimal access.

## Main definitions

* `PaperLib.RegeneratingCode.DependsOnCoords`, `PaperLib.RegeneratingCode.CanRepairNodeWith`:
  coordinate-dependence predicate and exact $(i, R)$-repair feasibility with total access $\omega$
  and download bandwidth $\beta$.
* `PaperLib.RegeneratingCode.nodeRepairBandwidth`, `PaperLib.RegeneratingCode.nodeRepairAccess`,
  `PaperLib.RegeneratingCode.repairBandwidth`, `PaperLib.RegeneratingCode.repairAccess`: per-node
  and global repair bandwidth and repair access.
* `PaperLib.RegeneratingCode.IsOptimalRepair`, `PaperLib.RegeneratingCode.IsOptimalAccess`,
  `PaperLib.RegeneratingCode.IsSystematicOptimalAccess`,
  `PaperLib.RegeneratingCode.repairGroupNodes`, `PaperLib.RegeneratingCode.IsGroupOptimalAccess`:
  optimal repair, optimal access, systematic optimal access, and group optimal access predicates.

## Main results

* `PaperLib.RegeneratingCode.canRepairNodeWith_of_determined_on_coords`,
  `PaperLib.RegeneratingCode.nodeRepairAccess_le_sum_card_of_determined`,
  `PaperLib.RegeneratingCode.nodeRepairBandwidth_le_nodeRepairAccess`,
  `PaperLib.RegeneratingCode.repairBandwidth_le_repairAccess`: coordinate-determination upper
  bounds and $\beta \le \omega$.
* `PaperLib.RegeneratingCode.IsMDSArrayCode.mul_nodeRepairBandwidth_ge`,
  `PaperLib.RegeneratingCode.IsMDSArrayCode.div_le_nodeRepairBandwidth`,
  `PaperLib.RegeneratingCode.IsMDSArrayCode.div_le_repairBandwidth`: the exact-repair cut-set
  lower bounds over $\mathbb{N}$ and $\mathbb{Q}$.
* `PaperLib.RegeneratingCode.IsOptimalAccess.isOptimalRepair`,
  `PaperLib.RegeneratingCode.IsOptimalAccess.isSystematicOptimalAccess`,
  `PaperLib.RegeneratingCode.IsMDSArrayCode.isOptimalAccess_iff_forall_le`,
  `PaperLib.RegeneratingCode.IsMDSArrayCode.isGroupOptimalAccess_iff_forall_le`: optimal-access
  implications and upper-bound characterizations.

## References

* A. G. Dimakis, P. B. Godfrey, M. J. Wainwright, and K. Ramchandran, *Network Coding for
  Distributed Storage Systems*, IEEE INFOCOM 2007, 2000–2008 (DOI: `10.1109/infcom.2007.232`).
* K. V. Rashmi, N. B. Shah, and P. V. Kumar, *Optimal Exact-Regenerating Codes for Distributed
  Storage at the MSR and MBR Points via a Product-Matrix Construction*, IEEE Trans. Inform. Theory
  57 (2011), 5227–5239 (DOI: `10.1109/tit.2011.2159049`).
* I. Tamo, Z. Wang, and J. Bruck, *Zigzag Codes: MDS Array Codes With Optimal Rebuilding*, IEEE
  Trans. Inform. Theory 59 (2013), 1597–1616 (DOI: `10.1109/tit.2012.2227110`).
* J. Li, X. Tang, and U. Parampalli, *A Framework of Constructions of Minimal Storage Regenerating
  Codes With the Optimal Access/Update Property*, IEEE Trans. Inform. Theory 61 (2015),
  1920–1932 (DOI: `10.1109/tit.2015.2408600`).
* M. Ye and A. Barg, *Explicit Constructions of High-Rate MDS Array Codes With Optimal Repair
  Bandwidth*, IEEE Trans. Inform. Theory 63 (2017), 2001–2014
  (DOI: `10.1109/tit.2017.2661313`).
* S. B. Balaji and P. V. Kumar, *A Tight Lower Bound on the Sub-Packetization Level of
  Optimal-Access MSR and MDS Codes*, IEEE ISIT 2018, 2381–2385
  (DOI: `10.1109/isit.2018.8437486`).
-/

public section

namespace PaperLib.RegeneratingCode

/-! ### 1. Exact node-repair schemes, bandwidth, and access -/

/-- A function `f : (Fin l → F) → β` *depends only on coordinates in `I`* if any two inputs
agreeing on `I` have equal image under `f`. -/
def DependsOnCoords {F β : Type*} {l : ℕ} (f : (Fin l → F) → β) (I : Finset (Fin l)) : Prop :=
  ∀ ⦃x y : Fin l → F⦄, (∀ a ∈ I, x a = y a) → f x = f y

/-- Definitional unfolding of `DependsOnCoords`. -/
theorem dependsOnCoords_def {F β : Type*} {l : ℕ} (f : (Fin l → F) → β)
    (I : Finset (Fin l)) :
    DependsOnCoords f I ↔ ∀ ⦃x y : Fin l → F⦄, (∀ a ∈ I, x a = y a) → f x = f y := Iff.rfl

/-- Node `i` of array code `𝒞 ⊆ (Fin n → Fin l → F)` can be repaired from helper set
`R : Finset (Fin n)` with total access `ωTotal` and download bandwidth `βTotal` if there exist
per-helper coordinate subsets `I j` of size `ω j`, helper encoders `f j : (Fin l → F) →
(Fin (β j) → F)` depending only on `I j`, and a decoder `g` recovering `c i` for every `c ∈ 𝒞`,
with `∑ j, β j = βTotal` and `∑ j, ω j = ωTotal`. -/
def CanRepairNodeWith {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n)
    (R : Finset (Fin n)) (ωTotal βTotal : ℕ) : Prop :=
  ∃ (ω β : R → ℕ)
    (I : R → Finset (Fin l))
    (f : ∀ j : R, (Fin l → F) → (Fin (β j) → F))
    (g : (∀ j : R, Fin (β j) → F) → (Fin l → F)),
    (∀ j : R, (I j).card = ω j) ∧
    (∀ j : R, DependsOnCoords (f j) (I j)) ∧
    (∀ c ∈ 𝒞, g (fun j ↦ f j (c j.1)) = c i) ∧
    (∑ j : R, β j) = βTotal ∧
    (∑ j : R, ω j) = ωTotal

/-- Definitional unfolding of `CanRepairNodeWith`. -/
theorem canRepairNodeWith_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n)
    (R : Finset (Fin n)) (ωTotal βTotal : ℕ) :
    CanRepairNodeWith 𝒞 i R ωTotal βTotal ↔
      ∃ (ω β : R → ℕ)
        (I : R → Finset (Fin l))
        (f : ∀ j : R, (Fin l → F) → (Fin (β j) → F))
        (g : (∀ j : R, Fin (β j) → F) → (Fin l → F)),
        (∀ j : R, (I j).card = ω j) ∧
        (∀ j : R, DependsOnCoords (f j) (I j)) ∧
        (∀ c ∈ 𝒞, g (fun j ↦ f j (c j.1)) = c i) ∧
        (∑ j : R, β j) = βTotal ∧
        (∑ j : R, ω j) = ωTotal := Iff.rfl

/-- Minimum download volume $\beta_i^*(\mathcal{C}, R)$ for repairing node `i` from helpers `R`. -/
noncomputable def nodeRepairBandwidth {F : Type*} {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) (R : Finset (Fin n)) : ℕ :=
  sInf {b : ℕ | ∃ w : ℕ, CanRepairNodeWith 𝒞 i R w b}

/-- Definitional unfolding of `nodeRepairBandwidth`. -/
theorem nodeRepairBandwidth_def {F : Type*} {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) (R : Finset (Fin n)) :
    nodeRepairBandwidth 𝒞 i R = sInf {b : ℕ | ∃ w : ℕ, CanRepairNodeWith 𝒞 i R w b} := by
  simp only [nodeRepairBandwidth]

/-- Minimum accessed-symbol count $\omega_i^*(\mathcal{C}, R)$ for repairing node `i` from `R`. -/
noncomputable def nodeRepairAccess {F : Type*} {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) (R : Finset (Fin n)) : ℕ :=
  sInf {w : ℕ | ∃ b : ℕ, CanRepairNodeWith 𝒞 i R w b}

/-- Definitional unfolding of `nodeRepairAccess`. -/
theorem nodeRepairAccess_def {F : Type*} {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) (R : Finset (Fin n)) :
    nodeRepairAccess 𝒞 i R = sInf {w : ℕ | ∃ b : ℕ, CanRepairNodeWith 𝒞 i R w b} := by
  simp only [nodeRepairAccess]

/-- Global repair bandwidth $\beta(\mathcal{C}) = \max_i \beta_i^*(\mathcal{C}, [n] \setminus
\{i\})$. -/
noncomputable def repairBandwidth {F : Type*} {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ nodeRepairBandwidth 𝒞 i (Finset.univ.erase i)

/-- Definitional unfolding of `repairBandwidth`. -/
theorem repairBandwidth_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) :
    repairBandwidth 𝒞 =
      Finset.univ.sup fun i : Fin n ↦ nodeRepairBandwidth 𝒞 i (Finset.univ.erase i) := by
  simp only [repairBandwidth]

/-- Global repair access $\omega(\mathcal{C}) = \max_i \omega_i^*(\mathcal{C}, [n] \setminus
\{i\})$. -/
noncomputable def repairAccess {F : Type*} {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ nodeRepairAccess 𝒞 i (Finset.univ.erase i)

/-- Definitional unfolding of `repairAccess`. -/
theorem repairAccess_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) :
    repairAccess 𝒞 =
      Finset.univ.sup fun i : Fin n ↦ nodeRepairAccess 𝒞 i (Finset.univ.erase i) := by
  simp only [repairAccess]

/-- Upper bound on `nodeRepairBandwidth` from any valid `(i, R)`-repair scheme. -/
theorem nodeRepairBandwidth_le {F : Type*} {n l w b : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} {i : Fin n} {R : Finset (Fin n)}
    (h : CanRepairNodeWith 𝒞 i R w b) :
    nodeRepairBandwidth 𝒞 i R ≤ b :=
  Nat.sInf_le ⟨w, h⟩

/-- Upper bound on `nodeRepairAccess` from any valid `(i, R)`-repair scheme. -/
theorem nodeRepairAccess_le {F : Type*} {n l w b : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} {i : Fin n} {R : Finset (Fin n)}
    (h : CanRepairNodeWith 𝒞 i R w b) :
    nodeRepairAccess 𝒞 i R ≤ w :=
  Nat.sInf_le ⟨b, h⟩

/-- Every node's all-helper repair bandwidth is at most `repairBandwidth 𝒞`. -/
theorem le_repairBandwidth {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) :
    nodeRepairBandwidth 𝒞 i (Finset.univ.erase i) ≤ repairBandwidth 𝒞 :=
  Finset.le_sup (f := fun j : Fin n ↦ nodeRepairBandwidth 𝒞 j (Finset.univ.erase j))
    (Finset.mem_univ i)

/-- Every node's all-helper repair access is at most `repairAccess 𝒞`. -/
theorem le_repairAccess {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) :
    nodeRepairAccess 𝒞 i (Finset.univ.erase i) ≤ repairAccess 𝒞 :=
  Finset.le_sup (f := fun j : Fin n ↦ nodeRepairAccess 𝒞 j (Finset.univ.erase j))
    (Finset.mem_univ i)

/-- **Coordinate-determination repair scheme**: if the coordinates `(c j.1 a)_{j : R, a ∈ I j}`
uniquely determine `c i` across `c ∈ 𝒞`, then downloading those raw coordinates repairs `i` with
both access and bandwidth equal to `∑ j : R, (I j).card`. -/
theorem canRepairNodeWith_of_determined_on_coords {F : Type*} [Nonempty F] {n l : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} {i : Fin n} {R : Finset (Fin n)}
    (I : R → Finset (Fin l))
    (hdet : ∀ ⦃c₁ c₂ : Fin n → Fin l → F⦄, c₁ ∈ 𝒞 → c₂ ∈ 𝒞 →
      (∀ (j : R) (a : Fin l), a ∈ I j → c₁ j.1 a = c₂ j.1 a) → c₁ i = c₂ i) :
    CanRepairNodeWith 𝒞 i R (∑ j : R, (I j).card) (∑ j : R, (I j).card) := by
  classical
  let ω : R → ℕ := fun j ↦ (I j).card
  let emb : ∀ j : R, Fin (ω j) ↪o Fin l := fun j ↦ (I j).orderEmbOfFin rfl
  let f : ∀ j : R, (Fin l → F) → (Fin (ω j) → F) := fun j x m ↦ x (emb j m)
  let g : (∀ j : R, Fin (ω j) → F) → (Fin l → F) := fun y ↦
    if hex : ∃ c ∈ 𝒞, (fun j ↦ f j (c j.1)) = y then hex.choose i
    else fun _ ↦ Classical.arbitrary F
  refine ⟨ω, ω, I, f, g, fun _ ↦ rfl, fun j x y hxy ↦ funext fun m ↦ ?_, fun c hc ↦ ?_, rfl, rfl⟩
  · exact hxy (emb j m) ((I j).orderEmbOfFin_mem rfl m)
  · have hex : ∃ c' ∈ 𝒞, (fun j ↦ f j (c' j.1)) = fun j ↦ f j (c j.1) := ⟨c, hc, rfl⟩
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hc', heq_f⟩ := hex.choose_spec
    refine hdet hc' hc fun j a ha ↦ ?_
    have ha_r : a ∈ Set.range (emb j) := by
      rw [Finset.range_orderEmbOfFin (I j) rfl]; exact ha
    obtain ⟨m, rfl⟩ := ha_r
    exact congrFun (congrFun heq_f j) m

/-- Upper bound on `nodeRepairAccess` (and `nodeRepairBandwidth`) from coordinate determination. -/
theorem nodeRepairAccess_le_sum_card_of_determined {F : Type*} [Nonempty F] {n l : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} {i : Fin n} {R : Finset (Fin n)}
    (I : R → Finset (Fin l))
    (hdet : ∀ ⦃c₁ c₂ : Fin n → Fin l → F⦄, c₁ ∈ 𝒞 → c₂ ∈ 𝒞 →
      (∀ (j : R) (a : Fin l), a ∈ I j → c₁ j.1 a = c₂ j.1 a) → c₁ i = c₂ i) :
    nodeRepairAccess 𝒞 i R ≤ ∑ j : R, (I j).card :=
  nodeRepairAccess_le (canRepairNodeWith_of_determined_on_coords I hdet)

/-- Replacing helper functions by raw coordinate readouts converts any `(w, b)`-repair scheme into
a `(w, w)`-repair scheme. -/
theorem CanRepairNodeWith.to_raw_access {F : Type*} [Nonempty F] {n l w b : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} {i : Fin n} {R : Finset (Fin n)}
    (h : CanRepairNodeWith 𝒞 i R w b) :
    CanRepairNodeWith 𝒞 i R w w := by
  classical
  obtain ⟨ω, β, I, f, g, hI, hdep, hrec, _, hw⟩ := h
  let emb : ∀ j : R, Fin (ω j) ↪o Fin l := fun j ↦ (I j).orderEmbOfFin (hI j)
  let f' : ∀ j : R, (Fin l → F) → (Fin (ω j) → F) := fun j x m ↦ x (emb j m)
  let lift : ∀ j : R, (Fin (ω j) → F) → (Fin l → F) := fun j y a ↦
    if hex : ∃ m : Fin (ω j), emb j m = a then y hex.choose else Classical.arbitrary F
  let g' : (∀ j : R, Fin (ω j) → F) → (Fin l → F) := fun y ↦ g (fun j ↦ f j (lift j (y j)))
  refine ⟨ω, ω, I, f', g', hI, fun j x y hxy ↦ funext fun m ↦ ?_, fun c hc ↦ ?_, hw, hw⟩
  · exact hxy (emb j m) ((I j).orderEmbOfFin_mem (hI j) m)
  · have h_eq : (fun j ↦ f j (lift j (f' j (c j.1)))) = fun j ↦ f j (c j.1) := by
      funext j
      refine hdep j fun a ha ↦ ?_
      have ha_r : a ∈ Set.range (emb j) := by
        rw [Finset.range_orderEmbOfFin (I j) (hI j)]; exact ha
      obtain ⟨m, rfl⟩ := ha_r
      have hex : ∃ m' : Fin (ω j), emb j m' = emb j m := ⟨m, rfl⟩
      dsimp only [lift, f']
      rw [dite_eq_left_of_eq_true (eq_true hex), (emb j).injective hex.choose_spec]
    dsimp only [g']
    rw [h_eq, hrec c hc]

/-- **Bandwidth does not exceed access (per node)**: $\beta_i^*(\mathcal{C}, R) \le
\omega_i^*(\mathcal{C}, R)$. -/
theorem nodeRepairBandwidth_le_nodeRepairAccess {F : Type*} [Nonempty F] {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) (i : Fin n) (R : Finset (Fin n)) :
    nodeRepairBandwidth 𝒞 i R ≤ nodeRepairAccess 𝒞 i R := by
  by_cases hne : {w : ℕ | ∃ b : ℕ, CanRepairNodeWith 𝒞 i R w b}.Nonempty
  · obtain ⟨b, hmem⟩ := Nat.sInf_mem hne
    exact nodeRepairBandwidth_le hmem.to_raw_access
  · have h_emp1 : {w : ℕ | ∃ b : ℕ, CanRepairNodeWith 𝒞 i R w b} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have h_emp2 : {b : ℕ | ∃ w : ℕ, CanRepairNodeWith 𝒞 i R w b} = ∅ := by
      ext b; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw⟩; exact hne ⟨w, b, hw⟩
    simp [nodeRepairBandwidth, nodeRepairAccess, h_emp1, h_emp2]

/-- **Bandwidth does not exceed access (global)**: $\beta(\mathcal{C}) \le \omega(\mathcal{C})$. -/
theorem repairBandwidth_le_repairAccess {F : Type*} [Nonempty F] {n l : ℕ}
    (𝒞 : Set (Fin n → Fin l → F)) :
    repairBandwidth 𝒞 ≤ repairAccess 𝒞 := by
  rw [repairBandwidth_def, repairAccess_def]
  exact Finset.sup_mono_fun fun i _ ↦ nodeRepairBandwidth_le_nodeRepairAccess 𝒞 i _

/-! ### 2. Cut-set lower bound for MDS array codes -/

/-- Any `(n, k, l)` MDS array code can repair node `i` from any helper set `R` of size `|R| ≥ k`
by downloading all `|R| * l` symbols. -/
theorem IsMDSArrayCode.canRepairNodeWith_full {F : Type*} [Nonempty F] {n l k : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    (i : Fin n) {R : Finset (Fin n)} (hd : k ≤ R.card) :
    CanRepairNodeWith 𝒞 i R (R.card * l) (R.card * l) := by
  obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq hd
  have hsum : (∑ _ : R, (Finset.univ : Finset (Fin l)).card) = R.card * l := by simp
  rw [← hsum]
  refine canRepairNodeWith_of_determined_on_coords (fun _ ↦ Finset.univ)
    fun c₁ c₂ hc₁ hc₂ hall ↦ ?_
  have hc_eq : c₁ = c₂ := h.eq_of_eq_on_finset hScard hc₁ hc₂ fun j hj ↦
    funext fun a ↦ hall ⟨j, hSR hj⟩ a (Finset.mem_univ a)
  exact congrFun hc_eq i

private lemma sub_mul_choose_eq {d m : ℕ} (hm : m < d) :
    (d - m) * d.choose m = d * (d - 1).choose m := by
  have hmul := Nat.choose_mul (n := d) (k := d - m) (s := 1) (by omega)
  have h1 : d.choose (d - m) = d.choose m := Nat.choose_symm (by omega)
  have h2 : (d - 1).choose (d - m - 1) = (d - 1).choose m := by
    have : d - m - 1 = (d - 1) - m := by omega
    rw [this, Nat.choose_symm (by omega)]
  rw [h1, Nat.choose_one_right, Nat.choose_one_right, h2] at hmul
  linarith

private lemma single_cut_bandwidth_ge {F : Type*} [Finite F] [Nontrivial F] {n l k : ℕ}
    {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    {i : Fin n} {R S : Finset (Fin n)} (hiR : i ∉ R) (hSR : S ⊆ R) (hScard : S.card = k - 1)
    (hk1 : 1 ≤ k) {β : R → ℕ}
    (f : ∀ j : R, (Fin l → F) → (Fin (β j) → F))
    (g : (∀ j : R, Fin (β j) → F) → (Fin l → F))
    (hrec : ∀ c ∈ 𝒞, g (fun j ↦ f j (c j.1)) = c i) :
    l ≤ ∑ j ∈ R.attach.filter (fun j ↦ j.1 ∉ S), β j := by
  classical
  cases nonempty_fintype F
  have hiS : i ∉ S := fun hiS ↦ hiR (hSR hiS)
  have h_ins_card : (insert i S).card = k := by
    rw [Finset.card_insert_of_notMem hiS, hScard]; omega
  let z₀ : Fin l → F := fun _ ↦ Classical.arbitrary F
  have hsurj := (h.bijective_restrict h_ins_card).2
  let cwOf : (Fin l → F) → 𝒞 := fun v ↦
    (hsurj fun j ↦ if j.1 = i then v else z₀).choose
  have hcw_spec : ∀ v : Fin l → F, arrayRestrict (insert i S) (cwOf v).1 =
      (fun j ↦ if j.1 = i then v else z₀) := fun v ↦
    (hsurj fun j ↦ if j.1 = i then v else z₀).choose_spec
  let J := R.attach.filter (fun j ↦ j.1 ∉ S)
  let φ : (Fin l → F) → (∀ j : J, Fin (β j.1) → F) := fun v j ↦ f j.1 ((cwOf v).1 j.1.1)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ hφ
    have hf_all : (fun j : R ↦ f j ((cwOf v₁).1 j.1)) = fun j : R ↦ f j ((cwOf v₂).1 j.1) := by
      funext j
      by_cases hjS : j.1 ∈ S
      · have hj_ne : j.1 ≠ i := fun e ↦ hiR (e ▸ j.2)
        have hj_ins : j.1 ∈ insert i S := Finset.mem_insert_of_mem hjS
        have h1 := congrFun (hcw_spec v₁) ⟨j.1, hj_ins⟩
        have h2 := congrFun (hcw_spec v₂) ⟨j.1, hj_ins⟩
        simp only [arrayRestrict_apply, hj_ne, ↓reduceIte] at h1 h2
        rw [h1, h2]
      · exact congrFun hφ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach R j, hjS⟩⟩
    have hi_ins : i ∈ insert i S := Finset.mem_insert_self i S
    have hv₁ : (cwOf v₁).1 i = v₁ := by simpa using congrFun (hcw_spec v₁) ⟨i, hi_ins⟩
    have hv₂ : (cwOf v₂).1 i = v₂ := by simpa using congrFun (hcw_spec v₂) ⟨i, hi_ins⟩
    rw [← hv₁, ← hrec (cwOf v₁).1 (cwOf v₁).2, hf_all, hrec (cwOf v₂).1 (cwOf v₂).2, hv₂]
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  have hdom : Fintype.card (Fin l → F) = (Fintype.card F) ^ l := by simp
  have hcod : Fintype.card (∀ j : J, Fin (β j.1) → F) = (Fintype.card F) ^ (∑ j ∈ J, β j) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    exact congrArg (Fintype.card F ^ ·) (Finset.sum_coe_sort J β)
  rw [hdom, hcod] at hcard_le
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hcard_le

/-- **Exact-repair cut-set lower bound (integer form)**: for any `(n, k, l)` MDS array code `𝒞`
over a finite nontrivial alphabet `F` with `1 ≤ k`, `i ∉ R`, and `k ≤ R.card`,
`R.card * l ≤ (R.card + 1 - k) * nodeRepairBandwidth 𝒞 i R`. -/
theorem IsMDSArrayCode.mul_nodeRepairBandwidth_ge {F : Type*} [Finite F] [Nontrivial F]
    {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    (hk1 : 1 ≤ k) {i : Fin n} {R : Finset (Fin n)} (hiR : i ∉ R) (hd : k ≤ R.card) :
    R.card * l ≤ (R.card + 1 - k) * nodeRepairBandwidth 𝒞 i R := by
  classical
  have hne : {b : ℕ | ∃ w : ℕ, CanRepairNodeWith 𝒞 i R w b}.Nonempty :=
    ⟨R.card * l, R.card * l, h.canRepairNodeWith_full i hd⟩
  obtain ⟨w, hscheme⟩ := Nat.sInf_mem hne
  obtain ⟨ω, β, I, f, g, _, _, hrec, hb_eq, _⟩ := hscheme
  have hsum_cuts : (R.card.choose (k - 1)) * l ≤
      ((R.card - 1).choose (k - 1)) * nodeRepairBandwidth 𝒞 i R := by
    have h1 : ∑ _ ∈ R.powersetCard (k - 1), l ≤
        ∑ S ∈ R.powersetCard (k - 1), ∑ j ∈ R.attach.filter (fun j ↦ j.1 ∉ S), β j := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      obtain ⟨hSR, hScard⟩ := Finset.mem_powersetCard.mp hS
      exact single_cut_bandwidth_ge h hiR hSR hScard hk1 f g hrec
    have hlhs : (∑ _ ∈ R.powersetCard (k - 1), l) = (R.card.choose (k - 1)) * l := by
      simp [Finset.card_powersetCard]
    have hrhs : (∑ S ∈ R.powersetCard (k - 1), ∑ j ∈ R.attach.filter (fun j ↦ j.1 ∉ S), β j) =
        ((R.card - 1).choose (k - 1)) * nodeRepairBandwidth 𝒞 i R := by
      have hswap : (∑ S ∈ R.powersetCard (k - 1), ∑ j ∈ R.attach.filter (fun j ↦ j.1 ∉ S), β j) =
          ∑ j ∈ R.attach, ∑ _ ∈ (R.powersetCard (k - 1)).filter (fun S ↦ j.1 ∉ S), β j := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hinner : ∀ j ∈ R.attach,
          ((R.powersetCard (k - 1)).filter (fun S ↦ j.1 ∉ S)).card =
            (R.card - 1).choose (k - 1) := by
        intro j _
        have heq_set : (R.powersetCard (k - 1)).filter (fun S ↦ j.1 ∉ S) =
            (R.erase j.1).powersetCard (k - 1) := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
          tauto
        rw [heq_set, Finset.card_powersetCard, Finset.card_erase_of_mem j.2]
      calc (∑ j ∈ R.attach, ∑ _ ∈ (R.powersetCard (k - 1)).filter (fun S ↦ j.1 ∉ S), β j)
          = ∑ j ∈ R.attach, ((R.card - 1).choose (k - 1)) * β j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [hinner j hj]
        _ = ((R.card - 1).choose (k - 1)) * ∑ j : R, β j := by
            rw [← Finset.mul_sum]; rfl
        _ = ((R.card - 1).choose (k - 1)) * nodeRepairBandwidth 𝒞 i R := by
            rw [hb_eq, nodeRepairBandwidth_def]
    rwa [hlhs, hrhs] at h1
  have habs := sub_mul_choose_eq (d := R.card) (m := k - 1) (by omega)
  have hsub_eq : R.card - (k - 1) = R.card + 1 - k := by omega
  rw [hsub_eq] at habs
  have hpos : 0 < (R.card - 1).choose (k - 1) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc ((R.card - 1).choose (k - 1)) * (R.card * l)
      = (R.card * (R.card - 1).choose (k - 1)) * l := by ring
    _ = ((R.card + 1 - k) * R.card.choose (k - 1)) * l := by rw [← habs]
    _ = (R.card + 1 - k) * ((R.card.choose (k - 1)) * l) := by ring
    _ ≤ (R.card + 1 - k) * (((R.card - 1).choose (k - 1)) * nodeRepairBandwidth 𝒞 i R) :=
        Nat.mul_le_mul_left _ hsum_cuts
    _ = ((R.card - 1).choose (k - 1)) * ((R.card + 1 - k) * nodeRepairBandwidth 𝒞 i R) := by ring

/-- **Exact-repair cut-set lower bound (rational form)**:
`((R.card * l : ℚ) / (R.card + 1 - k : ℕ)) ≤ nodeRepairBandwidth 𝒞 i R ≤ nodeRepairAccess 𝒞 i R`.
-/
theorem IsMDSArrayCode.div_le_nodeRepairBandwidth {F : Type*} [Finite F] [Nontrivial F]
    {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    (hk1 : 1 ≤ k) {i : Fin n} {R : Finset (Fin n)} (hiR : i ∉ R) (hd : k ≤ R.card) :
    ((R.card * l : ℕ) : ℚ) / ((R.card + 1 - k : ℕ) : ℚ) ≤ (nodeRepairBandwidth 𝒞 i R : ℚ) ∧
      (nodeRepairBandwidth 𝒞 i R : ℚ) ≤ (nodeRepairAccess 𝒞 i R : ℚ) := by
  refine ⟨?_, Nat.cast_le.mpr (nodeRepairBandwidth_le_nodeRepairAccess 𝒞 i R)⟩
  have hpos : (0 : ℚ) < ((R.card + 1 - k : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < R.card + 1 - k)
  rw [div_le_iff₀ hpos]
  have hmul := h.mul_nodeRepairBandwidth_ge hk1 hiR hd
  have hcast : ((R.card * l : ℕ) : ℚ) ≤
      (((R.card + 1 - k) * nodeRepairBandwidth 𝒞 i R : ℕ) : ℚ) := Nat.cast_le.mpr hmul
  simpa [Nat.cast_mul, mul_comm] using hcast

/-- **All-helper repair lower bound**: when `1 ≤ k < n` and `[Nontrivial F]`,
`((n - 1) * l : ℚ) / (n - k : ℚ) ≤ repairBandwidth 𝒞 ≤ repairAccess 𝒞`. -/
theorem IsMDSArrayCode.div_le_repairBandwidth {F : Type*} [Finite F] [Nontrivial F]
    {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)} (h : IsMDSArrayCode 𝒞 k)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) ≤ (repairBandwidth 𝒞 : ℚ) ∧
      (repairBandwidth 𝒞 : ℚ) ≤ (repairAccess 𝒞 : ℚ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let R₀ : Finset (Fin n) := Finset.univ.erase i₀
  have hR₀_card : R₀.card = n - 1 := by simp [R₀]
  have hd : k ≤ R₀.card := by omega
  have hlow := (h.div_le_nodeRepairBandwidth hk1 (Finset.notMem_erase i₀ _) hd).1
  have hden : n - 1 + 1 - k = n - k := by omega
  rw [hR₀_card, hden] at hlow
  exact ⟨hlow.trans (Nat.cast_le.mpr (le_repairBandwidth 𝒞 i₀)),
    Nat.cast_le.mpr (repairBandwidth_le_repairAccess 𝒞)⟩

/-! ### 3. Optimal repair, optimal access, systematic optimal access, and group optimal access -/

/-- An array code `𝒞` has the *optimal repair property* as an `(n, k, l)` MDS array code if it is
an `(n, k, l)` MDS array code with `(repairBandwidth 𝒞 : ℚ) = ((n - 1) * l) / (n - k)`. -/
def IsOptimalRepair {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ) : Prop :=
  IsMDSArrayCode 𝒞 k ∧ (repairBandwidth 𝒞 : ℚ) = (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)

/-- Definitional unfolding of `IsOptimalRepair`. -/
theorem isOptimalRepair_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ) :
    IsOptimalRepair 𝒞 k ↔
      IsMDSArrayCode 𝒞 k ∧
        (repairBandwidth 𝒞 : ℚ) = (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) := Iff.rfl

/-- An array code `𝒞` has the *optimal access property* as an `(n, k, l)` MDS array code if it is
an `(n, k, l)` MDS array code with `(repairAccess 𝒞 : ℚ) = ((n - 1) * l) / (n - k)`. -/
def IsOptimalAccess {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ) : Prop :=
  IsMDSArrayCode 𝒞 k ∧ (repairAccess 𝒞 : ℚ) = (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)

/-- Definitional unfolding of `IsOptimalAccess`. -/
theorem isOptimalAccess_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ) :
    IsOptimalAccess 𝒞 k ↔
      IsMDSArrayCode 𝒞 k ∧
        (repairAccess 𝒞 : ℚ) = (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) := Iff.rfl

/-- An array code `𝒞` has *systematic optimal access* with respect to `S_sys` if it is an
`(n, k, l)` MDS array code and every systematic node `i ∈ S_sys` achieves all-helper repair access
`((n - 1) * l) / (n - k)`. -/
def IsSystematicOptimalAccess {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ)
    (S_sys : Finset (Fin n)) : Prop :=
  IsMDSArrayCode 𝒞 k ∧ ∀ i ∈ S_sys,
    (nodeRepairAccess 𝒞 i (Finset.univ.erase i) : ℚ) =
      (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ)

/-- Definitional unfolding of `IsSystematicOptimalAccess`. -/
theorem isSystematicOptimalAccess_def {F : Type*} {n l : ℕ} (𝒞 : Set (Fin n → Fin l → F)) (k : ℕ)
    (S_sys : Finset (Fin n)) :
    IsSystematicOptimalAccess 𝒞 k S_sys ↔
      IsMDSArrayCode 𝒞 k ∧ ∀ i ∈ S_sys,
        (nodeRepairAccess 𝒞 i (Finset.univ.erase i) : ℚ) =
          (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) := Iff.rfl

/-- Contiguous local repair group containing node `i : Fin (s * m)` when `s * m` nodes are
partitioned into `m` groups of size `s` (`j / s = i / s`). -/
def repairGroupNodes (s m : ℕ) (i : Fin (s * m)) : Finset (Fin (s * m)) :=
  Finset.univ.filter fun j : Fin (s * m) ↦ j.1 / s = i.1 / s

/-- Membership criterion for `repairGroupNodes`. -/
@[simp]
theorem mem_repairGroupNodes_iff {s m : ℕ} {i j : Fin (s * m)} :
    j ∈ repairGroupNodes s m i ↔ j.1 / s = i.1 / s := by
  simp [repairGroupNodes]

/-- Every local repair group `repairGroupNodes s m i` (`1 ≤ s`) has cardinality `s`. -/
theorem card_repairGroupNodes {s m : ℕ} (hs : 1 ≤ s) (i : Fin (s * m)) :
    (repairGroupNodes s m i).card = s := by
  have hi_div : i.1 / s < m := Nat.div_lt_of_lt_mul (by linarith [i.2])
  let emb : Fin s ↪ Fin (s * m) :=
    { toFun := fun u ↦ ⟨s * (i.1 / s) + u.1, by nlinarith [u.2]⟩
      inj' := fun u₁ u₂ h ↦ Fin.ext (by
        have hval : s * (i.1 / s) + u₁.1 = s * (i.1 / s) + u₂.1 := congrArg Fin.val h
        omega) }
  have heq : repairGroupNodes s m i = Finset.univ.map emb := by
    ext j
    simp only [mem_repairGroupNodes_iff, Finset.mem_map, Finset.mem_univ, true_and, emb]
    refine ⟨fun hj ↦ ⟨⟨j.1 % s, Nat.mod_lt _ hs⟩, Fin.ext ?_⟩, ?_⟩
    · change s * (i.1 / s) + j.1 % s = j.1
      have hmod := Nat.div_add_mod j.1 s
      rw [hj] at hmod; omega
    · rintro ⟨u, rfl⟩
      change (s * (i.1 / s) + u.1) / s = i.1 / s
      rw [add_comm (s * (i.1 / s)) u.1, mul_comm s (i.1 / s),
        Nat.add_mul_div_right u.1 (i.1 / s) hs, Nat.div_eq_of_lt u.2, zero_add]
  rw [heq, Finset.card_map, Finset.card_fin]

/-- An array code `𝒞 ⊆ (Fin (s * m) → Fin l → F)` has the *`(s, s + k - 1)`-group optimal access
property* if `𝒞` is an `(s * m, k, l)` MDS array code and for every node `i` and every helper set
`R ⊆ {i}ᶜ` of size `s + k - 1` containing `(repairGroupNodes s m i).erase i`, one has
`(nodeRepairAccess 𝒞 i R : ℚ) = ((s + k - 1) * l) / s`. -/
def IsGroupOptimalAccess {F : Type*} {s m l : ℕ} (𝒞 : Set (Fin (s * m) → Fin l → F))
    (k : ℕ) : Prop :=
  IsMDSArrayCode 𝒞 k ∧
    ∀ (i : Fin (s * m)) (R : Finset (Fin (s * m))),
      i ∉ R → R.card = s + k - 1 → (repairGroupNodes s m i).erase i ⊆ R →
        (nodeRepairAccess 𝒞 i R : ℚ) = (((s + k - 1) * l : ℕ) : ℚ) / (s : ℚ)

/-- Definitional unfolding of `IsGroupOptimalAccess`. -/
theorem isGroupOptimalAccess_def {F : Type*} {s m l : ℕ} (𝒞 : Set (Fin (s * m) → Fin l → F))
    (k : ℕ) :
    IsGroupOptimalAccess 𝒞 k ↔
      IsMDSArrayCode 𝒞 k ∧
        ∀ (i : Fin (s * m)) (R : Finset (Fin (s * m))),
          i ∉ R → R.card = s + k - 1 → (repairGroupNodes s m i).erase i ⊆ R →
            (nodeRepairAccess 𝒞 i R : ℚ) = (((s + k - 1) * l : ℕ) : ℚ) / (s : ℚ) := Iff.rfl

/-- **Optimal access implies optimal repair**: when `1 ≤ k < n` and `[Nontrivial F]`, every
optimal-access `(n, k, l)` MDS array code also has the optimal repair property. -/
theorem IsOptimalAccess.isOptimalRepair {F : Type*} [Finite F] [Nontrivial F]
    {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)} (hoa : IsOptimalAccess 𝒞 k)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    IsOptimalRepair 𝒞 k := by
  obtain ⟨hmds, hacc⟩ := hoa
  obtain ⟨hlow, hbw_le⟩ := hmds.div_le_repairBandwidth hk1 hkn
  exact ⟨hmds, le_antisymm (hbw_le.trans_eq hacc) hlow⟩

/-- **Optimal access implies systematic optimal access**: when `1 ≤ k < n` and `[Nontrivial F]`,
every optimal-access `(n, k, l)` MDS array code has systematic optimal access on every node subset.
-/
theorem IsOptimalAccess.isSystematicOptimalAccess {F : Type*} [Finite F] [Nontrivial F]
    {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)} (hoa : IsOptimalAccess 𝒞 k)
    (hk1 : 1 ≤ k) (hkn : k < n) (S_sys : Finset (Fin n)) :
    IsSystematicOptimalAccess 𝒞 k S_sys := by
  obtain ⟨hmds, hacc⟩ := hoa
  refine ⟨hmds, fun i _ ↦ le_antisymm ?_ ?_⟩
  · exact (Nat.cast_le.mpr (le_repairAccess 𝒞 i)).trans_eq hacc
  · have hR_card : (Finset.univ.erase i).card = n - 1 := by simp
    have hd : k ≤ (Finset.univ.erase i).card := by omega
    obtain ⟨hlow, hle⟩ := hmds.div_le_nodeRepairBandwidth hk1 (Finset.notMem_erase i _) hd
    have hden : n - 1 + 1 - k = n - k := by omega
    rw [hR_card, hden] at hlow
    exact hlow.trans hle

/-- Upper-bound criterion for `IsOptimalAccess` when `1 ≤ k < n` and `[Nontrivial F]`: since the
cut-set lower bound holds automatically, it suffices to bound each node's all-helper access above
by
`((n - 1) * l) / (n - k)`. -/
theorem IsMDSArrayCode.isOptimalAccess_iff_forall_le {F : Type*} [Finite F] [Nontrivial F]
    {n l k : ℕ} {𝒞 : Set (Fin n → Fin l → F)} (hmds : IsMDSArrayCode 𝒞 k)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    IsOptimalAccess 𝒞 k ↔
      ∀ i : Fin n,
        (nodeRepairAccess 𝒞 i (Finset.univ.erase i) : ℚ) ≤
          (((n - 1) * l : ℕ) : ℚ) / ((n - k : ℕ) : ℚ) := by
  refine ⟨fun ⟨_, hacc⟩ i ↦ (Nat.cast_le.mpr (le_repairAccess 𝒞 i)).trans_eq hacc, fun hall ↦ ?_⟩
  refine ⟨hmds, le_antisymm ?_ ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin n ↦ nodeRepairAccess 𝒞 i (Finset.univ.erase i))
    rw [repairAccess_def, hi₀]
    exact hall i₀
  · obtain ⟨hlow, hle⟩ := hmds.div_le_repairBandwidth hk1 hkn
    exact hlow.trans hle

/-- Upper-bound criterion for `IsGroupOptimalAccess` when `1 ≤ s`, `1 ≤ k`, and `[Nontrivial F]`.
-/
theorem IsMDSArrayCode.isGroupOptimalAccess_iff_forall_le {F : Type*} [Finite F] [Nontrivial F]
    {s m l k : ℕ} {𝒞 : Set (Fin (s * m) → Fin l → F)} (hmds : IsMDSArrayCode 𝒞 k)
    (hs : 1 ≤ s) (hk1 : 1 ≤ k) :
    IsGroupOptimalAccess 𝒞 k ↔
      ∀ (i : Fin (s * m)) (R : Finset (Fin (s * m))),
        i ∉ R → R.card = s + k - 1 → (repairGroupNodes s m i).erase i ⊆ R →
          (nodeRepairAccess 𝒞 i R : ℚ) ≤ (((s + k - 1) * l : ℕ) : ℚ) / (s : ℚ) := by
  refine ⟨fun ⟨_, h⟩ i R hiR hR hsub ↦ (h i R hiR hR hsub).le, fun hall ↦ ⟨hmds, ?_⟩⟩
  intro i R hiR hR hsub
  refine le_antisymm (hall i R hiR hR hsub) ?_
  have hd : k ≤ R.card := by omega
  obtain ⟨hlow, hle⟩ := hmds.div_le_nodeRepairBandwidth hk1 hiR hd
  have hden : s + k - 1 + 1 - k = s := by omega
  rw [hR, hden] at hlow
  exact hlow.trans hle

end PaperLib.RegeneratingCode
