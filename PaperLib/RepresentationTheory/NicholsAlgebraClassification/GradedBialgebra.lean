module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.CoradicalFiltration
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Associated Graded Bialgebra of the Coradical Filtration

Construction (under standard Lean axioms) of the associated graded bialgebra `GrH K H D` of a Hopf
algebra `H` over a
field `K` with respect to a splitting `D : FiltrationSplit K H` of the coradical filtration of
`K[G(H)]`.

## Main declarations

- `NicholsAlgebra.FiltrationSplit`: a stabilizing coradical filtration equipped with nested
  projections `Q n` and a retraction `rN`.
- `NicholsAlgebra.exists_filtrationSplit`: existence of a `FiltrationSplit K H` when
  `Module.Finite K H`.
- `NicholsAlgebra.GrH`: the associated graded `K`-bialgebra `gr H` built from a `FiltrationSplit`.
- `NicholsAlgebra.GrH.instBialgebra`: `Bialgebra K (GrH K H D)`.

## Source correspondence

- Montgomery, *Hopf Algebras and Their Actions on Rings* (CBMS 82, 1993), §5.2;
  Andruskiewitsch–Schneider (*MSRI Publ.* 43 (2002), §1.1–1.2), supplying the associated graded
  bialgebra `gr H` for `NicholsAlgebra.andruskiewitsch_schneider_pointed_coradical_eq_top`.
-/

open scoped TensorProduct

namespace NicholsAlgebra

universe u v

/-! ### 1. Backward Nested Projections for Stabilizing Filtrations -/

section NestedProjections

private lemma exists_nested_projs {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (U : ℕ → Submodule K M) (hmono : Monotone U) :
    ∀ N : ℕ, (∀ n ≥ N, U n = ⊤) →
      ∃ Q : ℕ → Module.End K M,
        (∀ n ≥ N, Q n = LinearMap.id) ∧
        (∀ n x, Q n x ∈ U n) ∧
        (∀ n x, x ∈ U n → Q n x = x) ∧
        (∀ a b, Q a ∘ₗ Q b = Q (min a b)) := by
  intro N
  induction N generalizing M with
  | zero =>
    intro htop
    exact ⟨fun _ ↦ LinearMap.id, fun _ _ ↦ rfl, fun n _ ↦ (htop n (Nat.zero_le n)) ▸ trivial,
      fun _ _ _ ↦ rfl, fun _ _ ↦ LinearMap.id_comp _⟩
  | succ N ih =>
    intro htop
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U N)
    let P : M →ₗ[K] U N := (U N).projectionOnto C hC
    let U' : ℕ → Submodule K (U N) := fun n ↦ (U n).comap (U N).subtype
    have hmono' : Monotone U' := fun a b hab ↦ Submodule.comap_mono (hmono hab)
    have htop' : ∀ n ≥ N, U' n = ⊤ := fun n hn ↦
      eq_top_iff.mpr fun x _ ↦ hmono hn x.2
    obtain ⟨Q', hQ'id, hQ'mem, hQ'fix, hQ'comp⟩ := ih U' hmono' htop'
    let Q : ℕ → Module.End K M := fun n ↦
      if N < n then LinearMap.id else (U N).subtype.comp ((Q' n).comp P)
    refine ⟨Q, fun n hn ↦ by simp [Q, Nat.lt_of_succ_le hn], fun n x ↦ ?_, fun n x hx ↦ ?_,
      fun a b ↦ ?_⟩
    · dsimp only [Q]
      split_ifs with hn
      · rw [htop n (Nat.succ_le_of_lt hn)]; trivial
      · exact hQ'mem n (P x)
    · dsimp only [Q]
      split_ifs with hn
      · rfl
      · have hle : n ≤ N := Nat.le_of_not_lt hn
        have hxN : x ∈ U N := hmono hle hx
        have hPx : P x = ⟨x, hxN⟩ := Submodule.projectionOnto_apply_left hC ⟨x, hxN⟩
        have hx' : (⟨x, hxN⟩ : U N) ∈ U' n := hx
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, hPx, hQ'fix n _ hx']
    · ext x
      by_cases ha : N < a <;> by_cases hb : N < b
      · have hab : N < min a b := lt_min ha hb
        simp [Q, ha, hb, hab]
      · have hab : min a b = b := min_eq_right (by omega)
        simp [Q, ha, hb, hab]
      · have hab : min a b = a := min_eq_left (by omega)
        simp [Q, ha, hb, hab]
      · have hab : ¬ (N < min a b) := by omega
        simp only [Q, ha, hb, hab, ite_false, LinearMap.comp_apply, Submodule.coe_subtype]
        have hPsub : P ((Q' b (P x) : U N) : M) = Q' b (P x) :=
          Submodule.projectionOnto_apply_left hC (Q' b (P x))
        rw [hPsub]
        exact congrArg Subtype.val (LinearMap.congr_fun (hQ'comp a b) (P x))

end NestedProjections

/-! ### 2. Coradical Filtration Splitting and Associated Graded Space -/

@[expose] public section GradedSpace

/-- The group-like subcoalgebra `K[G(H)]` inside `H`. -/
abbrev baseCoalg (K : Type u) (H : Type v) [Field K] [Ring H] [HopfAlgebra K H] :
    TauCeti.Subcoalgebra K H :=
  TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := H) Set.univ

/-- The `n`-th term of the coradical filtration of `baseCoalg K H`. -/
abbrev corrFilt (K : Type u) (H : Type v) [Field K] [Ring H] [HopfAlgebra K H] (n : ℕ) :
    Submodule K H :=
  coradicalFiltration (baseCoalg K H) n

/-- A splitting of a stabilizing coradical filtration `corrFilt K H` by nested projections `Q n`
and a linear retraction `rN : H →ₗ[K] corrFilt K H N`. -/
structure FiltrationSplit (K : Type u) (H : Type v) [Field K] [Ring H] [HopfAlgebra K H] where
  /-- Stabilization degree (at least `1`). -/
  N : ℕ
  /-- The stabilization degree is at least `1`. -/
  hN_ge_one : 1 ≤ N
  /-- The coradical filtration stabilizes at degree `N`. -/
  hstab : ∀ n ≥ N, corrFilt K H n = corrFilt K H N
  /-- Nested linear projections onto the filtration pieces inside `corrFilt K H N`. -/
  Q : ℕ → Module.End K (corrFilt K H N)
  /-- `Q n` is the identity above the stabilization degree `N`. -/
  hQ_id : ∀ n ≥ N, Q n = LinearMap.id
  /-- Image of `Q n` lies in `corrFilt K H n`. -/
  hQ_mem : ∀ n (x : corrFilt K H N), (Q n x : H) ∈ corrFilt K H n
  /-- `Q n` fixes elements of `corrFilt K H n`. -/
  hQ_fix : ∀ n (x : corrFilt K H N), (x : H) ∈ corrFilt K H n → Q n x = x
  /-- Nested compatibility `Q a ∘ Q b = Q (min a b)`. -/
  hQ_comp : ∀ a b, Q a ∘ₗ Q b = Q (min a b)
  /-- Linear retraction from `H` onto `corrFilt K H N`. -/
  rN : H →ₗ[K] corrFilt K H N
  /-- Left-inverse property of `rN` on `corrFilt K H N`. -/
  hrN_left : ∀ x : corrFilt K H N, rN (x : H) = x

/-- Carrier of the associated graded bialgebra `gr H` associated to a `FiltrationSplit K H`. -/
structure GrH (K : Type u) (H : Type v) [Field K] [Ring H] [HopfAlgebra K H]
    (D : FiltrationSplit K H) where
  /-- Underlying element of the top filtration piece `corrFilt K H D.N`. -/
  val : corrFilt K H D.N

variable {K : Type u} {H : Type v} [Field K] [Ring H] [HopfAlgebra K H]

lemma corrFilt_zero : corrFilt K H 0 = (baseCoalg K H).toSubmodule :=
  coradicalFiltration_zero (baseCoalg K H)

lemma corrFilt_one :
    corrFilt K H 1 = coalgebraWedge (baseCoalg K H).toSubmodule (baseCoalg K H).toSubmodule := by
  rw [corrFilt, coradicalFiltration_succ, coradicalFiltration_zero]

lemma one_mem_baseCoalg : (1 : H) ∈ baseCoalg K H := by
  have h : ((1 : GroupLike K H) : H) ∈ baseCoalg K H :=
    TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan (R := K) (C := H) (Set.mem_univ 1)
  simpa using h

lemma mul_mem_baseCoalg {x y : H} (hx : x ∈ baseCoalg K H) (hy : y ∈ baseCoalg K H) :
    x * y ∈ baseCoalg K H := by
  have hrg := TauCeti.GroupLike.range_liftGroupLikeBialgHom_eq_groupLikeSetSpan_toSubmodule K H
  have hx' : x ∈ LinearMap.range
      (MonoidAlgebra.liftGroupLikeBialgHom (R := K) (A := H) :
        MonoidAlgebra K (GroupLike K H) →ₗ[K] H) := hrg.symm ▸ hx
  have hy' : y ∈ LinearMap.range
      (MonoidAlgebra.liftGroupLikeBialgHom (R := K) (A := H) :
        MonoidAlgebra K (GroupLike K H) →ₗ[K] H) := hrg.symm ▸ hy
  rcases hx' with ⟨a, rfl⟩
  rcases hy' with ⟨b, rfl⟩
  have hmem : MonoidAlgebra.liftGroupLikeBialgHom (R := K) (A := H) (a * b) ∈
      (baseCoalg K H).toSubmodule := hrg ▸ ⟨a * b, rfl⟩
  simpa [map_mul] using hmem

lemma corrFilt_mul_mem {m n : ℕ} {x y : H}
    (hx : x ∈ corrFilt K H m) (hy : y ∈ corrFilt K H n) :
    x * y ∈ corrFilt K H (m + n) :=
  coradicalFiltration_mul_mem (baseCoalg K H) (fun _ _ ha hb ↦ mul_mem_baseCoalg ha hb) m n hx hy

/-- Any finite-dimensional Hopf algebra admits a `FiltrationSplit K H`. -/
lemma exists_filtrationSplit [Module.Finite K H] :
    Nonempty (FiltrationSplit K H) := by
  obtain ⟨N₀, hstab₀⟩ := exists_coradicalFiltration_stabilizes (baseCoalg K H)
  let N := max N₀ 1
  have hstab : ∀ n ≥ N, corrFilt K H n = corrFilt K H N := fun n hn ↦ by
    have h1 := hstab₀ n (le_trans (le_max_left N₀ 1) hn)
    have h2 := hstab₀ N (le_max_left N₀ 1)
    exact h1.trans h2.symm
  let U : ℕ → Submodule K (corrFilt K H N) :=
    fun n ↦ (corrFilt K H n).comap (corrFilt K H N).subtype
  have hmono : Monotone U := fun a b hab ↦
    Submodule.comap_mono (coradicalFiltration_mono (baseCoalg K H) hab)
  have htop : ∀ n ≥ N, U n = ⊤ := fun n hn ↦
    eq_top_iff.mpr fun x _ ↦ by
      change (x : H) ∈ corrFilt K H n
      rw [hstab n hn]; exact x.2
  obtain ⟨Q, hQ_id, hQ_mem, hQ_fix, hQ_comp⟩ := exists_nested_projs U hmono N htop
  obtain ⟨rN, hrN⟩ := LinearMap.exists_leftInverse_of_injective (corrFilt K H N).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨⟨N, le_max_right N₀ 1, hstab, Q, hQ_id, hQ_mem, hQ_fix, hQ_comp, rN,
    fun x ↦ LinearMap.congr_fun hrN x⟩⟩

namespace GrH

variable {D : FiltrationSplit K H}

lemma ext {x y : GrH K H D} (h : (x.val : H) = (y.val : H)) : x = y := by
  cases x; cases y; congr 1; exact Subtype.ext h

/-- Coerce an element of `GrH K H D` to `H`. -/
def toH (x : GrH K H D) : H := x.val.1

/-- Construct an element of `GrH K H D` from a membership proof in `corrFilt K H D.N`. -/
def ofMem {x : H} (hx : x ∈ corrFilt K H D.N) : GrH K H D := ⟨⟨x, hx⟩⟩

lemma corrFilt_le_N (D : FiltrationSplit K H) (n : ℕ) :
    corrFilt K H n ≤ corrFilt K H D.N := by
  by_cases h : n ≤ D.N
  · exact coradicalFiltration_mono (baseCoalg K H) h
  · rw [D.hstab n (Nat.le_of_not_le h)]

instance instAddCommGroup : AddCommGroup (GrH K H D) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := by apply ext; exact add_assoc _ _ _
  zero_add _ := by apply ext; exact zero_add _
  add_zero _ := by apply ext; exact add_zero _
  neg_add_cancel _ := by apply ext; exact neg_add_cancel _
  add_comm _ _ := by apply ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by apply ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by apply ext; exact zero_smul _ _
  nsmul_succ _ _ := by apply ext; exact succ_nsmul _ _
  zsmul_zero' _ := by apply ext; exact zero_smul _ _
  zsmul_succ' _ _ := by apply ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply ext; exact SubNegMonoid.zsmul_neg' _ _

instance instModule : Module K (GrH K H D) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := by apply ext; exact one_smul _ _
  mul_smul _ _ _ := by apply ext; exact mul_smul _ _ _
  smul_zero _ := by apply ext; exact smul_zero _
  smul_add _ _ _ := by apply ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply ext; exact add_smul _ _ _
  zero_smul _ := by apply ext; exact zero_smul _ _

/-- Linear equivalence between `GrH K H D` and `corrFilt K H D.N`. -/
def toSub (D : FiltrationSplit K H) : GrH K H D ≃ₗ[K] corrFilt K H D.N where
  toFun := GrH.val
  invFun := GrH.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFinite [Module.Finite K H] : Module.Finite K (GrH K H D) :=
  Module.Finite.equiv (toSub D).symm

/-- Canonical linear embedding `GrH K H D →ₗ[K] H`. -/
def ιN (D : FiltrationSplit K H) : GrH K H D →ₗ[K] H :=
  (corrFilt K H D.N).subtype.comp (toSub D).toLinearMap

/-- Linear retraction `H →ₗ[K] GrH K H D` induced by `D.rN`. -/
def rGr (D : FiltrationSplit K H) : H →ₗ[K] GrH K H D :=
  (toSub D).symm.toLinearMap.comp D.rN

lemma ιN_apply (x : GrH K H D) : ιN D x = x.toH := rfl

lemma ιN_injective : Function.Injective (ιN D) := fun _ _ h ↦ ext h

private lemma rGr_ιN (x : GrH K H D) : rGr D (ιN D x) = x := by
  apply ext; exact congrArg Subtype.val (D.hrN_left x.val)

private lemma ιN_rGr_of_mem {h : H} (hh : h ∈ corrFilt K H D.N) :
    ιN D (rGr D h) = h :=
  congrArg Subtype.val (D.hrN_left ⟨h, hh⟩)

/-- Filtration projection `Q_n` transported to `GrH K H D`. -/
def QGr (D : FiltrationSplit K H) (n : ℕ) : Module.End K (GrH K H D) :=
  (toSub D).symm.toLinearMap.comp ((D.Q n).comp (toSub D).toLinearMap)

private lemma QGr_id {n : ℕ} (hn : D.N ≤ n) : QGr D n = LinearMap.id := by
  ext x; simp [QGr, D.hQ_id n hn]

private lemma QGr_mem (n : ℕ) (x : GrH K H D) : (QGr D n x).toH ∈ corrFilt K H n :=
  D.hQ_mem n x.val

private lemma QGr_fix {n : ℕ} {x : GrH K H D} (hx : x.toH ∈ corrFilt K H n) : QGr D n x = x := by
  apply ext; exact congrArg Subtype.val (D.hQ_fix n x.val hx)

private lemma QGr_comp (a b : ℕ) : QGr D a ∘ₗ QGr D b = QGr D (min a b) := by
  ext x; apply ext; exact congrArg Subtype.val (LinearMap.congr_fun (D.hQ_comp a b) x.val)

/-- Homogeneous degree-`n` projection `π D n : GrH K H D →ₗ[K] GrH K H D`. -/
def π (D : FiltrationSplit K H) : ℕ → Module.End K (GrH K H D)
  | 0 => QGr D 0
  | n + 1 => QGr D (n + 1) - QGr D n

private lemma π_zero_eq : π D 0 = QGr D 0 := rfl

private lemma π_succ_eq (n : ℕ) : π D (n + 1) = QGr D (n + 1) - QGr D n := rfl

lemma π_eq_zero_of_gt {n : ℕ} (hn : D.N < n) : π D n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [π_succ_eq, QGr_id (by omega), QGr_id (by omega), sub_self]

lemma sum_π_eq_id : ∑ n ∈ Finset.range (D.N + 1), π D n = LinearMap.id := by
  have htel : ∀ k : ℕ, ∑ n ∈ Finset.range (k + 1), π D n = QGr D k := fun k ↦ by
    induction k with
    | zero => simp [π_zero_eq]
    | succ k ih => rw [Finset.sum_range_succ, ih, π_succ_eq, add_sub_cancel]
  rw [htel D.N, QGr_id le_rfl]

lemma sum_π_apply (x : GrH K H D) : ∑ n ∈ Finset.range (D.N + 1), π D n x = x := by
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (sum_π_eq_id (D := D)) x

lemma π_mem (n : ℕ) (x : GrH K H D) : (π D n x).toH ∈ corrFilt K H n := by
  cases n with
  | zero => exact QGr_mem 0 x
  | succ m =>
    exact (corrFilt K H (m + 1)).sub_mem (QGr_mem (m + 1) x)
      (coradicalFiltration_mono (baseCoalg K H) (Nat.le_succ m) (QGr_mem m x))

lemma π_eq_zero_of_mem_lt {m n : ℕ} {x : GrH K H D}
    (hx : x.toH ∈ corrFilt K H m) (hmn : m < n) : π D n x = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    have hmk : m ≤ k := Nat.lt_succ_iff.mp hmn
    have hx1 : x.toH ∈ corrFilt K H (k + 1) :=
      coradicalFiltration_mono (baseCoalg K H) (Nat.le_succ_of_le hmk) hx
    have hx0 : x.toH ∈ corrFilt K H k := coradicalFiltration_mono (baseCoalg K H) hmk hx
    simp [π_succ_eq, QGr_fix hx1, QGr_fix hx0]

lemma π_comp_π_self (n : ℕ) : π D n ∘ₗ π D n = π D n := by
  cases n with
  | zero => simp [π_zero_eq, QGr_comp]
  | succ k =>
    ext x
    simp only [π_succ_eq, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    have h1 := LinearMap.congr_fun (QGr_comp (D := D) (k + 1) (k + 1)) x
    have h2 := LinearMap.congr_fun (QGr_comp (D := D) (k + 1) k) x
    have h3 := LinearMap.congr_fun (QGr_comp (D := D) k (k + 1)) x
    have h4 := LinearMap.congr_fun (QGr_comp (D := D) k k) x
    simp only [LinearMap.comp_apply, min_self, min_eq_right (Nat.le_succ k),
      min_eq_left (Nat.le_succ k)] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, sub_self, sub_zero]

lemma π_comp_π_ne {a b : ℕ} (hab : a ≠ b) : π D a ∘ₗ π D b = 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ k =>
        simp only [π_zero_eq, π_succ_eq, LinearMap.sub_apply, map_sub]
        have h1 := LinearMap.congr_fun (QGr_comp (D := D) 0 (k + 1)) x
        have h2 := LinearMap.congr_fun (QGr_comp (D := D) 0 k) x
        simp only [LinearMap.comp_apply, Nat.zero_min] at h1 h2
        rw [h1, h2, sub_self]
    | succ j =>
      cases b with
      | zero => omega
      | succ k =>
        simp only [π_succ_eq, LinearMap.sub_apply, map_sub]
        have h1 := LinearMap.congr_fun (QGr_comp (D := D) (j + 1) (k + 1)) x
        have h2 := LinearMap.congr_fun (QGr_comp (D := D) (j + 1) k) x
        have h3 := LinearMap.congr_fun (QGr_comp (D := D) j (k + 1)) x
        have h4 := LinearMap.congr_fun (QGr_comp (D := D) j k) x
        simp only [LinearMap.comp_apply, min_eq_left (by omega : j + 1 ≤ k + 1),
          min_eq_left (by omega : j + 1 ≤ k), min_eq_left (by omega : j ≤ k + 1),
          min_eq_left (by omega : j ≤ k)] at h1 h2 h3 h4
        simp only [h1, h2, h3, h4, sub_self]
  · exact π_eq_zero_of_mem_lt (π_mem b x) hgt

@[simp]
lemma π_π_self (n : ℕ) (x : GrH K H D) : π D n (π D n x) = π D n x :=
  LinearMap.congr_fun (π_comp_π_self n) x

lemma π_π_ne {a b : ℕ} (hab : a ≠ b) (x : GrH K H D) : π D a (π D b x) = 0 :=
  LinearMap.congr_fun (π_comp_π_ne hab) x

private lemma π_sub_mem {n : ℕ} {x : GrH K H D} (hx : x.toH ∈ corrFilt K H (n + 1)) :
    (x - π D (n + 1) x).toH ∈ corrFilt K H n := by
  have h : x - π D (n + 1) x = QGr D n x := by
    rw [π_succ_eq, LinearMap.sub_apply, QGr_fix hx, sub_sub_cancel]
  rw [h]
  exact QGr_mem n x

lemma π_zero_of_mem {x : GrH K H D} (hx : x.toH ∈ corrFilt K H 0) : π D 0 x = x :=
  QGr_fix hx

/-! #### Raw ambient multiplication and comultiplication on `GrH K H D` -/

/-- Ambient multiplication of `H` restricted to `GrH K H D`. -/
def rawMul (x y : GrH K H D) : GrH K H D :=
  ofMem (corrFilt_le_N D _ (corrFilt_mul_mem x.val.2 y.val.2))

/-- Ambient unit `1 : H` viewed in `GrH K H D`. -/
def rawOne (D : FiltrationSplit K H) : GrH K H D :=
  ofMem (x := (1 : H)) (corrFilt_le_N D 0 (by rw [corrFilt_zero]; exact one_mem_baseCoalg))

@[simp]
lemma toH_rawMul (x y : GrH K H D) : (rawMul x y).toH = x.toH * y.toH := rfl

@[simp]
lemma toH_rawOne : (rawOne D).toH = 1 := rfl

private lemma rawMul_add (x y z : GrH K H D) : rawMul x (y + z) = rawMul x y + rawMul x z := by
  apply ext; exact mul_add _ _ _

private lemma add_rawMul (x y z : GrH K H D) : rawMul (x + y) z = rawMul x z + rawMul y z := by
  apply ext; exact add_mul _ _ _

private lemma rawMul_smul (r : K) (x y : GrH K H D) : rawMul x (r • y) = r • rawMul x y := by
  apply ext; exact Algebra.mul_smul_comm r _ _

private lemma smul_rawMul (r : K) (x y : GrH K H D) : rawMul (r • x) y = r • rawMul x y := by
  apply ext; exact Algebra.smul_mul_assoc r _ _

private lemma rawMul_assoc (x y z : GrH K H D) :
    rawMul (rawMul x y) z = rawMul x (rawMul y z) := by
  apply ext; exact mul_assoc _ _ _

private lemma rawMul_one (x : GrH K H D) : rawMul x (rawOne D) = x := by
  apply ext; exact mul_one x.toH

private lemma one_rawMul (x : GrH K H D) : rawMul (rawOne D) x = x := by
  apply ext; exact one_mul x.toH

private def rawMulLin (D : FiltrationSplit K H) : GrH K H D →ₗ[K] GrH K H D →ₗ[K] GrH K H D :=
  LinearMap.mk₂ K rawMul add_rawMul smul_rawMul rawMul_add rawMul_smul

private def rawMulT (D : FiltrationSplit K H) :
    (GrH K H D ⊗[K] GrH K H D) →ₗ[K] (GrH K H D ⊗[K] GrH K H D) →ₗ[K]
      (GrH K H D ⊗[K] GrH K H D) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun a b ↦ TensorProduct.map (rawMulLin D a) (rawMulLin D b))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [rawMulLin, TensorProduct.add_tmul])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [rawMulLin, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [rawMulLin, TensorProduct.tmul_add])
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [rawMulLin, TensorProduct.tmul_smul]))

private lemma rawMulT_tmul (a b c d : GrH K H D) :
    rawMulT D (a ⊗ₜ[K] b) (c ⊗ₜ[K] d) = rawMul a c ⊗ₜ[K] rawMul b d := rfl

private lemma map_ιN_rawMulT (s t : GrH K H D ⊗[K] GrH K H D) :
    TensorProduct.map (ιN D) (ιN D) (rawMulT D s t) =
      TensorProduct.map (ιN D) (ιN D) s * TensorProduct.map (ιN D) (ιN D) t := by
  induction s using TensorProduct.inductionOn with
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | tmul c d =>
      simp only [rawMulT_tmul, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rfl
    | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]

/-- Ambient comultiplication of `H` pulled back to `GrH K H D`. -/
noncomputable def rawComul (D : FiltrationSplit K H) :
    GrH K H D →ₗ[K] GrH K H D ⊗[K] GrH K H D :=
  TensorProduct.map (rGr D) (rGr D) ∘ₗ Coalgebra.comul ∘ₗ ιN D

/-- Ambient counit of `H` restricted to `GrH K H D`. -/
noncomputable def rawCounit (D : FiltrationSplit K H) : GrH K H D →ₗ[K] K :=
  Coalgebra.counit ∘ₗ ιN D

private lemma map_ιN_injective :
    Function.Injective (TensorProduct.map (ιN D) (ιN D)) :=
  Function.LeftInverse.injective (g := TensorProduct.map (rGr D) (rGr D)) fun t ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have h : rGr D ∘ₗ ιN D = LinearMap.id := LinearMap.ext rGr_ιN
    rw [h, TensorProduct.map_id, LinearMap.id_apply]

lemma map_ιN_rawComul (x : GrH K H D) :
    TensorProduct.map (ιN D) (ιN D) (rawComul D x) = Coalgebra.comul (R := K) (ιN D x) := by
  obtain ⟨z, hz⟩ : Coalgebra.comul (R := K) (ιN D x) ∈
      LinearMap.range (TensorProduct.map (corrFilt K H D.N).subtype (corrFilt K H D.N).subtype) :=
    coradicalFiltration_comul_mem_self (baseCoalg K H) D.N x.val.2
  rw [rawComul, LinearMap.comp_apply, LinearMap.comp_apply, ← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, ιN_rGr_of_mem a.2,
      ιN_rGr_of_mem b.2]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma rawComul_rawMul (x y : GrH K H D) :
    rawComul D (rawMul x y) = rawMulT D (rawComul D x) (rawComul D y) := by
  apply map_ιN_injective
  rw [map_ιN_rawComul, map_ιN_rawMulT, map_ιN_rawComul, map_ιN_rawComul]
  exact Bialgebra.comul_mul (R := K) x.toH y.toH

private lemma rawComul_rawOne : rawComul D (rawOne D) = rawOne D ⊗ₜ[K] rawOne D := by
  apply map_ιN_injective
  rw [map_ιN_rawComul, TensorProduct.map_tmul]
  change Coalgebra.comul (R := K) (1 : H) = (1 : H) ⊗ₜ[K] (1 : H)
  exact Bialgebra.comul_one

private lemma rawCounit_rawOne : rawCounit D (rawOne D) = 1 :=
  Bialgebra.counit_one

private lemma rawCounit_rawMul (x y : GrH K H D) :
    rawCounit D (rawMul x y) = rawCounit D x * rawCounit D y :=
  Bialgebra.counit_mul (R := K) x.toH y.toH

private lemma rawComul_coassoc (x : GrH K H D) :
    TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
        ((rawComul D).rTensor (GrH K H D) (rawComul D x)) =
      (rawComul D).lTensor (GrH K H D) (rawComul D x) := by
  have hinj : Function.Injective
      (TensorProduct.map (ιN D) (TensorProduct.map (ιN D) (ιN D))) :=
    Function.LeftInverse.injective
      (g := TensorProduct.map (rGr D) (TensorProduct.map (rGr D) (rGr D))) fun t ↦ by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
        have h : rGr D ∘ₗ ιN D = LinearMap.id := LinearMap.ext rGr_ιN
        rw [h, TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply]
  apply hinj
  have hL : ∀ t : GrH K H D ⊗[K] GrH K H D,
      TensorProduct.map (ιN D) (TensorProduct.map (ιN D) (ιN D))
          (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
            ((rawComul D).rTensor (GrH K H D) t)) =
        TensorProduct.assoc K H H H
          ((Coalgebra.comul (R := K)).rTensor H (TensorProduct.map (ιN D) (ιN D) t)) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have ha := map_ιN_rawComul a
      simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      rw [← ha]
      generalize rawComul D a = s
      induction s using TensorProduct.inductionOn with
      | tmul u v => simp
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hR : ∀ t : GrH K H D ⊗[K] GrH K H D,
      TensorProduct.map (ιN D) (TensorProduct.map (ιN D) (ιN D))
          ((rawComul D).lTensor (GrH K H D) t) =
        (Coalgebra.comul (R := K)).lTensor H (TensorProduct.map (ιN D) (ιN D) t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [map_ιN_rawComul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hL, hR, map_ιN_rawComul]
  exact Coalgebra.coassoc_apply (R := K) (ιN D x)

private lemma rTensor_rawCounit_rawComul (x : GrH K H D) :
    (rawCounit D).rTensor (GrH K H D) (rawComul D x) = 1 ⊗ₜ[K] x := by
  apply Function.LeftInverse.injective (g := (rGr D).lTensor K)
    (fun t ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have h : rGr D ∘ₗ ιN D = LinearMap.id := LinearMap.ext rGr_ιN
      rw [h, LinearMap.lTensor_id, LinearMap.id_apply])
    (f := (ιN D).lTensor K)
  have heq : (ιN D).lTensor K ∘ₗ (rawCounit D).rTensor (GrH K H D) =
      (Coalgebra.counit (R := K)).rTensor H ∘ₗ TensorProduct.map (ιN D) (ιN D) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have h : (ιN D).lTensor K ((rawCounit D).rTensor (GrH K H D) (rawComul D x)) =
      (Coalgebra.counit (R := K)).rTensor H (TensorProduct.map (ιN D) (ιN D) (rawComul D x)) :=
    LinearMap.congr_fun heq (rawComul D x)
  rw [h, map_ιN_rawComul, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul]

private lemma lTensor_rawCounit_rawComul (x : GrH K H D) :
    (rawCounit D).lTensor (GrH K H D) (rawComul D x) = x ⊗ₜ[K] 1 := by
  apply Function.LeftInverse.injective (g := (rGr D).rTensor K)
    (fun t ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have h : rGr D ∘ₗ ιN D = LinearMap.id := LinearMap.ext rGr_ιN
      rw [h, LinearMap.rTensor_id, LinearMap.id_apply])
    (f := (ιN D).rTensor K)
  have heq : (ιN D).rTensor K ∘ₗ (rawCounit D).lTensor (GrH K H D) =
      (Coalgebra.counit (R := K)).lTensor H ∘ₗ TensorProduct.map (ιN D) (ιN D) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have h : (ιN D).rTensor K ((rawCounit D).lTensor (GrH K H D) (rawComul D x)) =
      (Coalgebra.counit (R := K)).lTensor H (TensorProduct.map (ιN D) (ιN D) (rawComul D x)) :=
    LinearMap.congr_fun heq (rawComul D x)
  rw [h, map_ιN_rawComul, Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul]

/-- Key filtration vanishing: `Δ(F_m)` has zero `(π_i ⊗ π_j)` component whenever `m < i + j`. -/
lemma map_π_rawComul_eq_zero_of_lt {m i j : ℕ} {x : GrH K H D}
    (hx : x.toH ∈ corrFilt K H m) (hlt : m < i + j) :
    TensorProduct.map (π D i) (π D j) (rawComul D x) = 0 := by
  have hΔ := coradicalFiltration_comul_mem (baseCoalg K H) m hx
  let f : H ⊗[K] H →ₗ[K] GrH K H D ⊗[K] GrH K H D :=
    TensorProduct.map (π D i ∘ₗ rGr D) (π D j ∘ₗ rGr D)
  have hker : (⨆ k ∈ Finset.range (m + 1),
      LinearMap.range (TensorProduct.map (corrFilt K H k).subtype
        (corrFilt K H (m - k)).subtype)) ≤ LinearMap.ker f := by
    refine iSup₂_le fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rintro _ ⟨s, rfl⟩
    change f (TensorProduct.map (corrFilt K H k).subtype (corrFilt K H (m - k)).subtype s) = 0
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [f, TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.comp_apply]
      have ha : (rGr D a.1).toH ∈ corrFilt K H k := by
        rw [← ιN_apply, ιN_rGr_of_mem (corrFilt_le_N D k a.2)]; exact a.2
      have hb : (rGr D b.1).toH ∈ corrFilt K H (m - k) := by
        rw [← ιN_apply, ιN_rGr_of_mem (corrFilt_le_N D (m - k) b.2)]; exact b.2
      by_cases hki : k < i
      · rw [π_eq_zero_of_mem_lt ha hki, TensorProduct.zero_tmul]
      · have hmj : m - k < j := by omega
        rw [π_eq_zero_of_mem_lt hb hmj, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  have hzero : f (Coalgebra.comul (R := K) (ιN D x)) = 0 := hker hΔ
  simpa [f, rawComul, TensorProduct.map_comp] using hzero

private lemma map_π_rawComul_eq_of_mem_succ {m i j : ℕ} {x : GrH K H D}
    (hx : x.toH ∈ corrFilt K H (m + 1)) (hij : i + j = m + 1) :
    TensorProduct.map (π D i) (π D j) (rawComul D (π D (m + 1) x)) =
      TensorProduct.map (π D i) (π D j) (rawComul D x) := by
  have hsub := π_sub_mem (D := D) hx
  have h0 := map_π_rawComul_eq_zero_of_lt (D := D) (i := i) (j := j) hsub (by omega)
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0.symm

/-! ### 3. Associated Graded Bialgebra Structure on `GrH K H D` -/

/-- Associated graded multiplication on `GrH K H D`. -/
def mulGr (x y : GrH K H D) : GrH K H D :=
  ∑ m ∈ Finset.range (D.N + 1), ∑ n ∈ Finset.range (D.N + 1),
    π D (m + n) (rawMul (π D m x) (π D n y))

private lemma π_rawMul_π_left {a b : ℕ} {u v : GrH K H D}
    (hu : u.toH ∈ corrFilt K H a) (hv : v.toH ∈ corrFilt K H b) :
    π D (a + b) (rawMul (π D a u) v) = π D (a + b) (rawMul u v) := by
  cases a with
  | zero => rw [π_zero_of_mem hu]
  | succ k =>
    have hsub := π_sub_mem (D := D) hu
    have hmul : (rawMul (u - π D (k + 1) u) v).toH ∈ corrFilt K H (k + b) :=
      corrFilt_mul_mem hsub hv
    have h0 := π_eq_zero_of_mem_lt (D := D) hmul (by omega : k + b < k + 1 + b)
    have hlin : rawMul (u - π D (k + 1) u) v = rawMul u v - rawMul (π D (k + 1) u) v := by
      apply ext; exact sub_mul _ _ _
    rw [hlin, map_sub, sub_eq_zero] at h0
    exact h0.symm

private lemma π_rawMul_π_right {a b : ℕ} {u v : GrH K H D}
    (hu : u.toH ∈ corrFilt K H a) (hv : v.toH ∈ corrFilt K H b) :
    π D (a + b) (rawMul u (π D b v)) = π D (a + b) (rawMul u v) := by
  cases b with
  | zero => rw [π_zero_of_mem hv]
  | succ k =>
    have hsub := π_sub_mem (D := D) hv
    have hmul : (rawMul u (v - π D (k + 1) v)).toH ∈ corrFilt K H (a + k) :=
      corrFilt_mul_mem hu hsub
    have h0 := π_eq_zero_of_mem_lt (D := D) hmul (by omega : a + k < a + (k + 1))
    have hlin : rawMul u (v - π D (k + 1) v) = rawMul u v - rawMul u (π D (k + 1) v) := by
      apply ext; exact mul_sub _ _ _
    rw [hlin, map_sub, sub_eq_zero] at h0
    exact h0.symm

private lemma mulGr_π (a b : ℕ) (x y : GrH K H D) :
    mulGr (π D a x) (π D b y) = π D (a + b) (rawMul (π D a x) (π D b y)) := by
  by_cases ha : a ≤ D.N
  · by_cases hb : b ≤ D.N
    · unfold mulGr
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [π_π_self, π_π_self]
        · intro n _ hnb
          rw [π_π_ne hnb, show rawMul (π D a (π D a x)) 0 = 0 by apply ext; exact mul_zero _,
            map_zero]
        · intro hb'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)) hb'
      · intro m _ hma
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [π_π_ne hma, show rawMul 0 (π D n (π D b y)) = 0 by apply ext; exact zero_mul _,
          map_zero]
      · intro ha'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) ha'
    · have hb0 : π D b y = 0 := by rw [π_eq_zero_of_gt (by omega)]; rfl
      have h0 : rawMul (π D a x) 0 = 0 := by apply ext; exact mul_zero _
      rw [hb0, h0, map_zero]
      unfold mulGr
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [map_zero, show rawMul (π D m (π D a x)) 0 = 0 by apply ext; exact mul_zero _, map_zero]
  · have ha0 : π D a x = 0 := by rw [π_eq_zero_of_gt (by omega)]; rfl
    have h0 : rawMul 0 (π D b y) = 0 := by apply ext; exact zero_mul _
    rw [ha0, h0, map_zero]
    unfold mulGr
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    rw [map_zero, show rawMul 0 (π D n (π D b y)) = 0 by apply ext; exact zero_mul _, map_zero]

lemma mulGr_add (x y z : GrH K H D) :
    mulGr x (y + z) = mulGr x y + mulGr x z := by
  simp only [mulGr, map_add, rawMul_add, Finset.sum_add_distrib]

lemma add_mulGr (x y z : GrH K H D) :
    mulGr (x + y) z = mulGr x z + mulGr y z := by
  simp only [mulGr, map_add, add_rawMul, Finset.sum_add_distrib]

lemma mulGr_smul (r : K) (x y : GrH K H D) :
    mulGr x (r • y) = r • mulGr x y := by
  simp only [mulGr, map_smul, rawMul_smul, Finset.smul_sum]

lemma smul_mulGr (r : K) (x y : GrH K H D) :
    mulGr (r • x) y = r • mulGr x y := by
  simp only [mulGr, map_smul, smul_rawMul, Finset.smul_sum]

lemma mulGr_assoc (x y z : GrH K H D) :
    mulGr (mulGr x y) z = mulGr x (mulGr y z) := by
  have hhom : ∀ a b c : ℕ,
      mulGr (mulGr (π D a x) (π D b y)) (π D c z) =
        mulGr (π D a x) (mulGr (π D b y) (π D c z)) := fun a b c ↦ by
    rw [mulGr_π, mulGr_π, mulGr_π, mulGr_π,
      π_rawMul_π_left (corrFilt_mul_mem (π_mem a x) (π_mem b y)) (π_mem c z),
      π_rawMul_π_right (π_mem a x) (corrFilt_mul_mem (π_mem b y) (π_mem c z)),
      Nat.add_assoc, rawMul_assoc]
  conv_lhs => rw [← sum_π_apply x, ← sum_π_apply y, ← sum_π_apply z]
  conv_rhs => rw [← sum_π_apply x, ← sum_π_apply y, ← sum_π_apply z]
  have hsumL : ∀ (s : Finset ℕ) (f : ℕ → GrH K H D) (w : GrH K H D),
      mulGr (∑ i ∈ s, f i) w = ∑ i ∈ s, mulGr (f i) w := fun s f w ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mulGr, map_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [show rawMul 0 _ = 0 by apply ext; exact zero_mul _, map_zero]
    | insert a s ha ih => simp only [Finset.sum_insert ha, add_mulGr, ih]
  have hsumR : ∀ (s : Finset ℕ) (w : GrH K H D) (f : ℕ → GrH K H D),
      mulGr w (∑ i ∈ s, f i) = ∑ i ∈ s, mulGr w (f i) := fun s w f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mulGr, map_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [show rawMul _ 0 = 0 by apply ext; exact mul_zero _, map_zero]
    | insert a s ha ih => simp only [Finset.sum_insert ha, mulGr_add, ih]
  simp only [hsumL, hsumR]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ hhom a b c

private lemma π_zero_rawOne : π D 0 (rawOne D) = rawOne D :=
  π_zero_of_mem (by rw [corrFilt_zero]; exact one_mem_baseCoalg)

private lemma π_eq_zero_rawOne {n : ℕ} (hn : 0 < n) : π D n (rawOne D) = 0 :=
  π_eq_zero_of_mem_lt (m := 0) (by rw [corrFilt_zero]; exact one_mem_baseCoalg) hn

lemma mulGr_one (x : GrH K H D) : mulGr x (rawOne D) = x := by
  conv_lhs => rw [← sum_π_apply x, ← π_zero_rawOne (D := D)]
  have hsumL : ∀ (s : Finset ℕ) (f : ℕ → GrH K H D) (w : GrH K H D),
      mulGr (∑ i ∈ s, f i) w = ∑ i ∈ s, mulGr (f i) w := fun s f w ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mulGr, map_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [show rawMul 0 _ = 0 by apply ext; exact zero_mul _, map_zero]
    | insert a s ha ih => simp only [Finset.sum_insert ha, add_mulGr, ih]
  rw [hsumL]
  conv_rhs => rw [← sum_π_apply x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mulGr_π, π_zero_rawOne, Nat.add_zero, rawMul_one, π_π_self]

lemma one_mulGr (x : GrH K H D) : mulGr (rawOne D) x = x := by
  conv_lhs => rw [← sum_π_apply x, ← π_zero_rawOne (D := D)]
  have hsumR : ∀ (s : Finset ℕ) (w : GrH K H D) (f : ℕ → GrH K H D),
      mulGr w (∑ i ∈ s, f i) = ∑ i ∈ s, mulGr w (f i) := fun s w f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mulGr, map_zero]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [show rawMul _ 0 = 0 by apply ext; exact mul_zero _, map_zero]
    | insert a s ha ih => simp only [Finset.sum_insert ha, mulGr_add, ih]
  rw [hsumR]
  conv_rhs => rw [← sum_π_apply x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mulGr_π, π_zero_rawOne, Nat.zero_add, one_rawMul, π_π_self]

lemma mulGr_zero (x : GrH K H D) : mulGr x 0 = 0 := by
  simpa using mulGr_smul (0 : K) x 0

lemma zero_mulGr (x : GrH K H D) : mulGr 0 x = 0 := by
  simpa using smul_mulGr (0 : K) 0 x

instance instRing : Ring (GrH K H D) where
  mul := mulGr
  one := rawOne D
  left_distrib := mulGr_add
  right_distrib := add_mulGr
  zero_mul := zero_mulGr
  mul_zero := mulGr_zero
  mul_assoc := mulGr_assoc
  one_mul := one_mulGr
  mul_one := mulGr_one

instance instAlgebra : Algebra K (GrH K H D) where
  algebraMap :=
    { toFun := fun r ↦ r • rawOne D
      map_one' := one_smul K (rawOne D)
      map_mul' := fun r s ↦ by
        change (r * s) • rawOne D = mulGr (r • rawOne D) (s • rawOne D)
        rw [smul_mulGr, mulGr_smul, mulGr_one, smul_smul]
      map_zero' := zero_smul K (rawOne D)
      map_add' := fun r s ↦ add_smul r s (rawOne D) }
  commutes' := fun r x ↦ by
    change mulGr (r • rawOne D) x = mulGr x (r • rawOne D)
    rw [smul_mulGr, one_mulGr, mulGr_smul, mulGr_one]
  smul_def' := fun r x ↦ by
    change r • x = mulGr (r • rawOne D) x
    rw [smul_mulGr, one_mulGr]

lemma one_def : (1 : GrH K H D) = rawOne D := rfl

@[simp]
lemma π_zero_one : π D 0 1 = 1 := π_zero_rawOne

lemma π_eq_zero_one {n : ℕ} (hn : 0 < n) : π D n 1 = 0 := π_eq_zero_rawOne hn

lemma π_mul_π (a b : ℕ) (x y : GrH K H D) :
    π D a x * π D b y = π D (a + b) (rawMul (π D a x) (π D b y)) :=
  mulGr_π a b x y

lemma π_mul_eq_rawMul_of_zero {x y : GrH K H D}
    (hx : x.toH ∈ corrFilt K H 0) (hy : y.toH ∈ corrFilt K H 0) :
    x * y = rawMul x y := by
  rw [← π_zero_of_mem hx, ← π_zero_of_mem hy, π_mul_π, Nat.zero_add,
    π_zero_of_mem (corrFilt_mul_mem (π_mem 0 x) (π_mem 0 y))]

lemma π_zero_mul (x y : GrH K H D) : π D 0 (x * y) = rawMul (π D 0 x) (π D 0 y) := by
  conv_lhs => rw [← sum_π_apply x, ← sum_π_apply y]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single 0]
  · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single 0]
    · rw [π_mul_π, Nat.zero_add, π_π_self,
        π_zero_of_mem (corrFilt_mul_mem (π_mem 0 x) (π_mem 0 y))]
    · intro n _ hn0
      rw [π_mul_π, Nat.zero_add]
      exact π_π_ne hn0.symm _
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · intro m _ hm0
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [π_mul_π]
    exact π_π_ne (by omega : 0 ≠ m + n) _
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma π_zero_mul_eq (x y : GrH K H D) : π D 0 (x * y) = π D 0 x * π D 0 y := by
  rw [π_zero_mul, π_mul_eq_rawMul_of_zero (π_mem 0 x) (π_mem 0 y)]

lemma π_mul_zero_right (a : ℕ) (x y : GrH K H D) :
    π D a (π D a x * y) = π D a x * π D 0 y := by
  conv_lhs => rw [← sum_π_apply y]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single 0]
  · rw [π_mul_π, Nat.add_zero, π_π_self]
  · intro n _ hn0
    rw [π_mul_π]
    exact π_π_ne (by omega : a ≠ a + n) _
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma π_mul_zero_left (a : ℕ) (x y : GrH K H D) :
    π D a (π D 0 x * y) = π D 0 x * π D a y := by
  by_cases ha : a ≤ D.N
  · conv_lhs => rw [← sum_π_apply y]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single a]
    · rw [π_mul_π, Nat.zero_add, π_π_self]
    · intro n _ hna
      rw [π_mul_π, Nat.zero_add]
      exact π_π_ne hna.symm _
    · intro ha'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) ha'
  · rw [π_eq_zero_of_gt (by omega), LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]

lemma π_mul_eq_self_of_zero_right {a : ℕ} {x y : GrH K H D}
    (hx : π D a x = x) (hy : π D 0 y = y) : π D a (x * y) = x * y := by
  rw [← hx, ← hy, π_mul_π, Nat.add_zero, π_π_self]

lemma π_mul_eq_self_of_zero_left {a : ℕ} {x y : GrH K H D}
    (hx : π D 0 x = x) (hy : π D a y = y) : π D a (x * y) = x * y := by
  rw [← hx, ← hy, π_mul_π, Nat.zero_add, π_π_self]

/-! #### Graded comultiplication, counit, and `Bialgebra K (GrH K H D)` -/

/-- The `(i, j)`-graded component of the associated graded comultiplication on `GrH K H D`. -/
noncomputable def comulComp (D : FiltrationSplit K H) (i j : ℕ) :
    GrH K H D →ₗ[K] GrH K H D ⊗[K] GrH K H D :=
  TensorProduct.map (π D i) (π D j) ∘ₗ rawComul D ∘ₗ π D (i + j)

/-- Associated graded comultiplication on `GrH K H D`. -/
noncomputable def comulGr (D : FiltrationSplit K H) :
    GrH K H D →ₗ[K] GrH K H D ⊗[K] GrH K H D :=
  ∑ i ∈ Finset.range (D.N + 1), ∑ j ∈ Finset.range (D.N + 1), comulComp D i j

/-- Associated graded counit on `GrH K H D`. -/
noncomputable def counitGr (D : FiltrationSplit K H) : GrH K H D →ₗ[K] K :=
  rawCounit D ∘ₗ π D 0

lemma sum_map_π_eq_id (D : FiltrationSplit K H) :
    ∑ i ∈ Finset.range (D.N + 1), ∑ j ∈ Finset.range (D.N + 1),
      TensorProduct.map (π D i) (π D j) = LinearMap.id := by
  apply TensorProduct.ext'; intro x y
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_π_apply]

lemma ext_π₂ {s t : GrH K H D ⊗[K] GrH K H D}
    (h : ∀ i ≤ D.N, ∀ j ≤ D.N,
      TensorProduct.map (π D i) (π D j) s = TensorProduct.map (π D i) (π D j) t) : s = t := by
  have hs := LinearMap.congr_fun (sum_map_π_eq_id D) s
  have ht := LinearMap.congr_fun (sum_map_π_eq_id D) t
  simp only [LinearMap.sum_apply, LinearMap.id_apply] at hs ht
  rw [← hs, ← ht]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma ext_π₃ {s t : GrH K H D ⊗[K] (GrH K H D ⊗[K] GrH K H D)}
    (h : ∀ a ≤ D.N, ∀ b ≤ D.N, ∀ c ≤ D.N,
      TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c)) s =
        TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c)) t) : s = t := by
  have hid : ∑ a ∈ Finset.range (D.N + 1), ∑ b ∈ Finset.range (D.N + 1),
      ∑ c ∈ Finset.range (D.N + 1),
        TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c)) = LinearMap.id := by
    apply TensorProduct.ext'; intro x yz
    induction yz using TensorProduct.inductionOn with
    | tmul y z =>
      simp only [LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      have h1 : ∀ a b, ∑ c ∈ Finset.range (D.N + 1),
          π D a x ⊗ₜ[K] (π D b y ⊗ₜ[K] π D c z) = π D a x ⊗ₜ[K] (π D b y ⊗ₜ[K] z) := fun a b ↦ by
        rw [← TensorProduct.tmul_sum, ← TensorProduct.tmul_sum, sum_π_apply]
      have h2 : ∀ a, ∑ b ∈ Finset.range (D.N + 1),
          π D a x ⊗ₜ[K] (π D b y ⊗ₜ[K] z) = π D a x ⊗ₜ[K] (y ⊗ₜ[K] z) := fun a ↦ by
        rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_π_apply]
      simp_rw [h1, h2]
      rw [← TensorProduct.sum_tmul, sum_π_apply]
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  have hs := LinearMap.congr_fun hid s
  have ht := LinearMap.congr_fun hid t
  simp only [LinearMap.sum_apply, LinearMap.id_apply] at hs ht
  rw [← hs, ← ht]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
    Finset.sum_congr rfl fun c hc ↦
      h a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
        b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
        c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))

lemma map_π_comulGr {a b : ℕ} (ha : a ≤ D.N) (hb : b ≤ D.N) (x : GrH K H D) :
    TensorProduct.map (π D a) (π D b) (comulGr D x) =
      TensorProduct.map (π D a) (π D b) (rawComul D (π D (a + b) x)) := by
  have hcomp : ∀ i j : ℕ,
      TensorProduct.map (π D a) (π D b) (comulComp D i j x) =
        TensorProduct.map (π D a ∘ₗ π D i) (π D b ∘ₗ π D j) (rawComul D (π D (i + j) x)) :=
    fun i j ↦ by
      rw [comulComp, LinearMap.comp_apply, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := TensorProduct.map (π D a) (π D b)),
        ← TensorProduct.map_comp]
  simp only [comulGr, LinearMap.sum_apply, map_sum, hcomp]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [π_comp_π_self, π_comp_π_self]
    · intro j _ hjb
      rw [π_comp_π_ne hjb.symm, TensorProduct.map_zero_right, LinearMap.zero_apply]
    · intro hb'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)) hb'
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [π_comp_π_ne hia.symm, TensorProduct.map_zero_left, LinearMap.zero_apply]
  · intro ha'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) ha'

lemma comulGr_coassoc :
    TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D) ∘ₗ
        (comulGr D).rTensor (GrH K H D) ∘ₗ comulGr D =
      (comulGr D).lTensor (GrH K H D) ∘ₗ comulGr D := by
  ext x
  apply ext_π₃
  intro a ha b hb c hc
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hLHS : TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
        (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
          ((comulGr D).rTensor (GrH K H D) (comulGr D x))) =
      TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
        ((TensorProduct.map (π D a) (π D b) ∘ₗ rawComul D).rTensor (GrH K H D)
          (TensorProduct.map (π D (a + b)) (π D c) (comulGr D x))) := by
    have h1 : ∀ t : GrH K H D ⊗[K] GrH K H D,
        TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
            (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
              ((comulGr D).rTensor (GrH K H D) t)) =
          TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
            ((TensorProduct.map (π D a) (π D b) ∘ₗ rawComul D).rTensor (GrH K H D)
              (TensorProduct.map (π D (a + b)) (π D c) t)) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply]
        have hcomp : TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
              (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
                (comulGr D u ⊗ₜ[K] v)) =
            TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
              (TensorProduct.map (π D a) (π D b) (comulGr D u) ⊗ₜ[K] π D c v) := by
          generalize comulGr D u = s
          induction s using TensorProduct.inductionOn with
          | tmul p q => simp
          | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
        rw [hcomp, map_π_comulGr ha hb]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    exact h1 (comulGr D x)
  have hRHS : TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
        ((comulGr D).lTensor (GrH K H D) (comulGr D x)) =
      (TensorProduct.map (π D b) (π D c) ∘ₗ rawComul D).lTensor (GrH K H D)
        (TensorProduct.map (π D a) (π D (b + c)) (comulGr D x)) := by
    have h1 : ∀ t : GrH K H D ⊗[K] GrH K H D,
        TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
            ((comulGr D).lTensor (GrH K H D) t) =
          (TensorProduct.map (π D b) (π D c) ∘ₗ rawComul D).lTensor (GrH K H D)
            (TensorProduct.map (π D a) (π D (b + c)) t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
          map_π_comulGr hb hc]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    exact h1 (comulGr D x)
  rw [hLHS, hRHS]
  by_cases habc : a + b + c ≤ D.N
  · have hab : a + b ≤ D.N := by omega
    have hbc : b + c ≤ D.N := by omega
    rw [map_π_comulGr hab hc, map_π_comulGr ha hbc, Nat.add_assoc a b c]
    have hdropL : ∀ y : GrH K H D, y.toH ∈ corrFilt K H (a + (b + c)) →
        (TensorProduct.map (π D a) (π D b) ∘ₗ rawComul D).rTensor (GrH K H D)
            (TensorProduct.map (π D (a + b)) (π D c) (rawComul D y)) =
          (TensorProduct.map (π D a) (π D b) ∘ₗ rawComul D).rTensor (GrH K H D)
            ((π D c).lTensor (GrH K H D) (rawComul D y)) := fun y hy ↦ by
      have hdecomp : (π D c).lTensor (GrH K H D) (rawComul D y) =
          ∑ p ∈ Finset.range (D.N + 1), TensorProduct.map (π D p) (π D c) (rawComul D y) := by
        rw [← LinearMap.sum_apply]
        congr 1; apply TensorProduct.ext'; intro u v
        simp only [LinearMap.sum_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
          ← TensorProduct.sum_tmul, sum_π_apply]
      rw [hdecomp, map_sum, Finset.sum_eq_single (a + b)]
      · intro p _ hpne
        by_cases hlt : p < a + b
        · have hkill : ∀ s : GrH K H D ⊗[K] GrH K H D,
              (TensorProduct.map (π D a) (π D b) ∘ₗ rawComul D).rTensor (GrH K H D)
                (TensorProduct.map (π D p) (π D c) s) = 0 := fun s ↦ by
            induction s using TensorProduct.inductionOn with
            | tmul u v =>
              simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
                map_π_rawComul_eq_zero_of_lt (π_mem p u) hlt, TensorProduct.zero_tmul]
            | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          exact hkill (rawComul D y)
        · rw [map_π_rawComul_eq_zero_of_lt hy (by omega : a + (b + c) < p + c), map_zero]
      · intro hab'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hab)) hab'
    have hdropR : ∀ y : GrH K H D, y.toH ∈ corrFilt K H (a + (b + c)) →
        (TensorProduct.map (π D b) (π D c) ∘ₗ rawComul D).lTensor (GrH K H D)
            (TensorProduct.map (π D a) (π D (b + c)) (rawComul D y)) =
          (TensorProduct.map (π D b) (π D c) ∘ₗ rawComul D).lTensor (GrH K H D)
            ((π D a).rTensor (GrH K H D) (rawComul D y)) := fun y hy ↦ by
      have hdecomp : (π D a).rTensor (GrH K H D) (rawComul D y) =
          ∑ q ∈ Finset.range (D.N + 1), TensorProduct.map (π D a) (π D q) (rawComul D y) := by
        rw [← LinearMap.sum_apply]
        congr 1; apply TensorProduct.ext'; intro u v
        simp only [LinearMap.sum_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
          ← TensorProduct.tmul_sum, sum_π_apply]
      rw [hdecomp, map_sum, Finset.sum_eq_single (b + c)]
      · intro q _ hqne
        by_cases hlt : q < b + c
        · have hkill : ∀ s : GrH K H D ⊗[K] GrH K H D,
              (TensorProduct.map (π D b) (π D c) ∘ₗ rawComul D).lTensor (GrH K H D)
                (TensorProduct.map (π D a) (π D q) s) = 0 := fun s ↦ by
            induction s using TensorProduct.inductionOn with
            | tmul u v =>
              simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
                map_π_rawComul_eq_zero_of_lt (π_mem q v) hlt, TensorProduct.tmul_zero]
            | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          exact hkill (rawComul D y)
        · rw [map_π_rawComul_eq_zero_of_lt hy (by omega : a + (b + c) < a + q), map_zero]
      · intro hbc'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hbc)) hbc'
    rw [hdropL _ (π_mem _ x), hdropR _ (π_mem _ x)]
    have hL2 : ∀ s : GrH K H D ⊗[K] GrH K H D,
        TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
            ((TensorProduct.map (π D a) (π D b) ∘ₗ rawComul D).rTensor (GrH K H D)
              ((π D c).lTensor (GrH K H D) s)) =
          TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
            (TensorProduct.assoc K (GrH K H D) (GrH K H D) (GrH K H D)
              ((rawComul D).rTensor (GrH K H D) s)) := fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize rawComul D u = t
        induction t using TensorProduct.inductionOn with
        | tmul p q => simp
        | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hR2 : ∀ s : GrH K H D ⊗[K] GrH K H D,
        (TensorProduct.map (π D b) (π D c) ∘ₗ rawComul D).lTensor (GrH K H D)
            ((π D a).rTensor (GrH K H D) s) =
          TensorProduct.map (π D a) (TensorProduct.map (π D b) (π D c))
            ((rawComul D).lTensor (GrH K H D) s) := fun s ↦ by
      induction s using TensorProduct.inductionOn with
      | tmul u v => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hL2, hR2, rawComul_coassoc]
  · have hL0 : TensorProduct.map (π D (a + b)) (π D c) (comulGr D x) = 0 := by
      by_cases hab : a + b ≤ D.N
      · rw [map_π_comulGr hab hc, π_eq_zero_of_gt (n := a + b + c) (by omega),
          LinearMap.zero_apply, map_zero, map_zero]
      · rw [π_eq_zero_of_gt (n := a + b) (by omega), TensorProduct.map_zero_left,
          LinearMap.zero_apply]
    have hR0 : TensorProduct.map (π D a) (π D (b + c)) (comulGr D x) = 0 := by
      by_cases hbc : b + c ≤ D.N
      · rw [map_π_comulGr ha hbc, π_eq_zero_of_gt (n := a + (b + c)) (by omega),
          LinearMap.zero_apply, map_zero, map_zero]
      · rw [π_eq_zero_of_gt (n := b + c) (by omega), TensorProduct.map_zero_right,
          LinearMap.zero_apply]
    rw [hL0, hR0, map_zero, map_zero, map_zero]

lemma rTensor_counitGr_comp_comulGr :
    (counitGr D).rTensor (GrH K H D) ∘ₗ comulGr D = TensorProduct.mk K K (GrH K H D) 1 := by
  ext x
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, comulGr, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single 0]
  · conv_rhs => rw [← sum_π_apply x, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : (counitGr D).rTensor (GrH K H D) (comulComp D 0 j x) =
        (rawCounit D).rTensor (GrH K H D)
          (TensorProduct.map (π D 0) (π D j) (rawComul D (π D j x))) := by
      simp only [comulComp, Nat.zero_add, LinearMap.comp_apply]
      generalize rawComul D (π D j x) = s
      induction s using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, counitGr, LinearMap.comp_apply,
          π_π_self]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [h0]
    have hfull : (rawCounit D).rTensor (GrH K H D)
          (TensorProduct.map (π D 0) (π D j) (rawComul D (π D j x))) =
        (rawCounit D).rTensor (GrH K H D) ((π D j).lTensor (GrH K H D) (rawComul D (π D j x))) := by
      have hdecomp : (π D j).lTensor (GrH K H D) (rawComul D (π D j x)) =
          ∑ i ∈ Finset.range (D.N + 1),
            TensorProduct.map (π D i) (π D j) (rawComul D (π D j x)) := by
        rw [← LinearMap.sum_apply]
        congr 1; apply TensorProduct.ext'; intro u v
        simp only [LinearMap.sum_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
          ← TensorProduct.sum_tmul, sum_π_apply]
      rw [hdecomp, map_sum, Finset.sum_eq_single 0]
      · intro i _ hi0
        rw [map_π_rawComul_eq_zero_of_lt (π_mem j x) (by omega), map_zero]
      · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0'
    rw [hfull]
    have heq : (rawCounit D).rTensor (GrH K H D) ∘ₗ (π D j).lTensor (GrH K H D) =
        (π D j).lTensor K ∘ₗ (rawCounit D).rTensor (GrH K H D) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hcomm : (rawCounit D).rTensor (GrH K H D)
          ((π D j).lTensor (GrH K H D) (rawComul D (π D j x))) =
        (π D j).lTensor K ((rawCounit D).rTensor (GrH K H D) (rawComul D (π D j x))) :=
      LinearMap.congr_fun heq (rawComul D (π D j x))
    rw [hcomm, rTensor_rawCounit_rawComul, LinearMap.lTensor_tmul, π_π_self]
  · intro i _ hi0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [comulComp, LinearMap.comp_apply]
    generalize rawComul D (π D (i + j) x) = s
    induction s using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, counitGr, LinearMap.comp_apply,
        π_π_ne hi0.symm, map_zero, TensorProduct.zero_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

lemma lTensor_counitGr_comp_comulGr :
    (counitGr D).lTensor (GrH K H D) ∘ₗ comulGr D = (TensorProduct.mk K (GrH K H D) K).flip 1 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, comulGr,
    LinearMap.sum_apply, map_sum]
  conv_rhs => rw [← sum_π_apply x, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · have h0 : (counitGr D).lTensor (GrH K H D) (comulComp D i 0 x) =
        (rawCounit D).lTensor (GrH K H D)
          (TensorProduct.map (π D i) (π D 0) (rawComul D (π D i x))) := by
      simp only [comulComp, Nat.add_zero, LinearMap.comp_apply]
      generalize rawComul D (π D i x) = s
      induction s using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, counitGr, LinearMap.comp_apply,
          π_π_self]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [h0]
    have hfull : (rawCounit D).lTensor (GrH K H D)
          (TensorProduct.map (π D i) (π D 0) (rawComul D (π D i x))) =
        (rawCounit D).lTensor (GrH K H D) ((π D i).rTensor (GrH K H D) (rawComul D (π D i x))) := by
      have hdecomp : (π D i).rTensor (GrH K H D) (rawComul D (π D i x)) =
          ∑ j ∈ Finset.range (D.N + 1),
            TensorProduct.map (π D i) (π D j) (rawComul D (π D i x)) := by
        rw [← LinearMap.sum_apply]
        congr 1; apply TensorProduct.ext'; intro u v
        simp only [LinearMap.sum_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
          ← TensorProduct.tmul_sum, sum_π_apply]
      rw [hdecomp, map_sum, Finset.sum_eq_single 0]
      · intro j _ hj0
        rw [map_π_rawComul_eq_zero_of_lt (π_mem i x) (by omega), map_zero]
      · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0'
    rw [hfull]
    have heq : (rawCounit D).lTensor (GrH K H D) ∘ₗ (π D i).rTensor (GrH K H D) =
        (π D i).rTensor K ∘ₗ (rawCounit D).lTensor (GrH K H D) :=
      TensorProduct.ext' fun _ _ ↦ rfl
    have hcomm : (rawCounit D).lTensor (GrH K H D)
          ((π D i).rTensor (GrH K H D) (rawComul D (π D i x))) =
        (π D i).rTensor K ((rawCounit D).lTensor (GrH K H D) (rawComul D (π D i x))) :=
      LinearMap.congr_fun heq (rawComul D (π D i x))
    rw [hcomm, lTensor_rawCounit_rawComul, LinearMap.rTensor_tmul, π_π_self]
  · intro j _ hj0
    simp only [comulComp, LinearMap.comp_apply]
    generalize rawComul D (π D (i + j) x) = s
    induction s using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, counitGr, LinearMap.comp_apply,
        π_π_ne hj0.symm, map_zero, TensorProduct.tmul_zero]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

noncomputable instance instCoalgebra : Coalgebra K (GrH K H D) where
  comul := comulGr D
  counit := counitGr D
  coassoc := comulGr_coassoc
  rTensor_counit_comp_comul := rTensor_counitGr_comp_comulGr
  lTensor_counit_comp_comul := lTensor_counitGr_comp_comulGr

lemma counitGr_one : counitGr D 1 = 1 := by
  simp only [counitGr, LinearMap.comp_apply, one_def, π_zero_rawOne, rawCounit_rawOne]

lemma counitGr_mul {x y : GrH K H D} :
    counitGr D (x * y) = counitGr D x * counitGr D y := by
  simp only [counitGr, LinearMap.comp_apply, π_zero_mul, rawCounit_rawMul]

lemma comulGr_one : comulGr D 1 = 1 := by
  apply ext_π₂; intro i hi j hj
  rw [map_π_comulGr hi hj, one_def]
  change TensorProduct.map (π D i) (π D j) (rawComul D (π D (i + j) (rawOne D))) =
    TensorProduct.map (π D i) (π D j) (rawOne D ⊗ₜ[K] rawOne D)
  by_cases hij : i + j = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
    rw [Nat.zero_add, π_zero_rawOne, rawComul_rawOne]
  · rw [π_eq_zero_rawOne (Nat.pos_of_ne_zero hij), map_zero, map_zero, TensorProduct.map_tmul]
    by_cases hi0 : 0 < i
    · rw [π_eq_zero_rawOne hi0, TensorProduct.zero_tmul]
    · rw [π_eq_zero_rawOne (by omega : 0 < j), TensorProduct.tmul_zero]

lemma comulGr_mul {x y : GrH K H D} :
    comulGr D (x * y) = comulGr D x * comulGr D y := by
  have hhom : ∀ (a b : ℕ), a ≤ D.N → b ≤ D.N →
      comulGr D (π D a x * π D b y) = comulGr D (π D a x) * comulGr D (π D b y) := by
    intro a b ha hb
    apply ext_π₂; intro p hp q hq
    have hmul_comp : ∀ (s t : GrH K H D ⊗[K] GrH K H D),
        TensorProduct.map (π D p) (π D q) (s * t) =
          ∑ i ∈ Finset.range (D.N + 1), ∑ j ∈ Finset.range (D.N + 1),
            ∑ k ∈ Finset.range (D.N + 1), ∑ l ∈ Finset.range (D.N + 1),
              if p = i + k ∧ q = j + l then
                TensorProduct.map (π D p) (π D q)
                  (rawMulT D (TensorProduct.map (π D i) (π D j) s)
                    (TensorProduct.map (π D k) (π D l) t))
              else 0 := fun s t ↦ by
      have hs := LinearMap.congr_fun (sum_map_π_eq_id D) s
      have ht := LinearMap.congr_fun (sum_map_π_eq_id D) t
      simp only [LinearMap.sum_apply, LinearMap.id_apply] at hs ht
      conv_lhs => rw [← hs, ← ht]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hterm : ∀ u v : GrH K H D ⊗[K] GrH K H D,
          TensorProduct.map (π D p) (π D q)
              (TensorProduct.map (π D i) (π D j) u * TensorProduct.map (π D k) (π D l) v) =
            if p = i + k ∧ q = j + l then
              TensorProduct.map (π D p) (π D q)
                (rawMulT D (TensorProduct.map (π D i) (π D j) u)
                  (TensorProduct.map (π D k) (π D l) v))
            else 0 := fun u v ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul u₁ u₂ =>
          induction v using TensorProduct.inductionOn with
          | tmul v₁ v₂ =>
            simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, rawMulT_tmul,
              π_mul_π]
            split_ifs with hcond
            · rcases hcond with ⟨rfl, rfl⟩
              rw [π_π_self, π_π_self]
            · by_cases hpik : p = i + k
              · have hqjl : q ≠ j + l := fun hq' ↦ hcond ⟨hpik, hq'⟩
                rw [π_π_ne hqjl, TensorProduct.tmul_zero]
              · rw [π_π_ne hpik, TensorProduct.zero_tmul]
          | add _ _ h₁ h₂ =>
            simp only [map_add, mul_add, h₁, h₂]
            split_ifs <;> simp
        | add _ _ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, add_mul, h₁, h₂]
          split_ifs <;> simp
      exact hterm s t
    rw [hmul_comp]
    have hRHS_simp :
        (∑ i ∈ Finset.range (D.N + 1), ∑ j ∈ Finset.range (D.N + 1),
          ∑ k ∈ Finset.range (D.N + 1), ∑ l ∈ Finset.range (D.N + 1),
            if p = i + k ∧ q = j + l then
              TensorProduct.map (π D p) (π D q)
                (rawMulT D (TensorProduct.map (π D i) (π D j) (comulGr D (π D a x)))
                  (TensorProduct.map (π D k) (π D l) (comulGr D (π D b y))))
            else 0) =
        if p + q = a + b then
          TensorProduct.map (π D p) (π D q)
            (rawMulT D (rawComul D (π D a x)) (rawComul D (π D b y)))
        else 0 := by
      split_ifs with hpq
      · have hs := LinearMap.congr_fun (sum_map_π_eq_id D) (rawComul D (π D a x))
        have ht := LinearMap.congr_fun (sum_map_π_eq_id D) (rawComul D (π D b y))
        simp only [LinearMap.sum_apply, LinearMap.id_apply] at hs ht
        conv_rhs => rw [← hs, ← ht]
        rw [map_sum (g := rawMulT D), LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_sum (g := rawMulT D), LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hiN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hjN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hkN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hlN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [map_π_comulGr hiN hjN, map_π_comulGr hkN hlN]
        split_ifs with hcond
        · by_cases hija : i + j = a
          · have hklb : k + l = b := by omega
            rw [hija, hklb, π_π_self, π_π_self]
          · rw [π_π_ne hija, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero]
            by_cases hlt : a < i + j
            · rw [map_π_rawComul_eq_zero_of_lt (π_mem a x) hlt, map_zero, LinearMap.zero_apply,
                map_zero]
            · have hlt' : b < k + l := by omega
              rw [map_π_rawComul_eq_zero_of_lt (π_mem b y) hlt', map_zero, map_zero]
        · symm
          by_cases hlt1 : a < i + j
          · rw [map_π_rawComul_eq_zero_of_lt (π_mem a x) hlt1, map_zero, LinearMap.zero_apply,
              map_zero]
          · by_cases hlt2 : b < k + l
            · rw [map_π_rawComul_eq_zero_of_lt (π_mem b y) hlt2, map_zero, map_zero]
            · have hle : i + k < p ∨ j + l < q := by omega
              generalize rawComul D (π D a x) = u
              generalize rawComul D (π D b y) = v
              induction u using TensorProduct.inductionOn with
              | tmul u₁ u₂ =>
                induction v using TensorProduct.inductionOn with
                | tmul v₁ v₂ =>
                  simp only [TensorProduct.map_tmul, rawMulT_tmul]
                  rcases hle with hltp | hltq
                  · rw [π_eq_zero_of_mem_lt (corrFilt_mul_mem (π_mem i u₁) (π_mem k v₁)) hltp,
                      TensorProduct.zero_tmul]
                  · rw [π_eq_zero_of_mem_lt (corrFilt_mul_mem (π_mem j u₂) (π_mem l v₂)) hltq,
                      TensorProduct.tmul_zero]
                | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
              | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
      · refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
          Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ ?_
        split_ifs with hcond
        · have hiN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hjN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hkN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hlN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [map_π_comulGr hiN hjN, map_π_comulGr hkN hlN]
          by_cases hija : i + j = a
          · have hklb : k + l ≠ b := by omega
            rw [π_π_ne hklb, map_zero, map_zero, map_zero, map_zero]
          · rw [π_π_ne hija, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero]
        · rfl
    rw [hRHS_simp, map_π_comulGr hp hq, π_mul_π, ← rawComul_rawMul]
    split_ifs with hpq
    · rw [hpq, π_π_self]
      by_cases habN : a + b ≤ D.N
      · cases h : a + b with
        | zero =>
          have hmem : (rawMul (π D a x) (π D b y)).toH ∈ corrFilt K H 0 := by
            rw [← h]; exact corrFilt_mul_mem (π_mem a x) (π_mem b y)
          rw [π_zero_of_mem hmem]
        | succ m =>
          have hmem : (rawMul (π D a x) (π D b y)).toH ∈ corrFilt K H (m + 1) := by
            rw [← h]; exact corrFilt_mul_mem (π_mem a x) (π_mem b y)
          exact map_π_rawComul_eq_of_mem_succ hmem (hpq.trans h)
      · rw [π_eq_zero_of_gt (n := a + b) (by omega), LinearMap.zero_apply, map_zero, map_zero]
        symm
        exact map_π_rawComul_eq_zero_of_lt (rawMul (π D a x) (π D b y)).val.2 (by omega)
    · rw [π_π_ne hpq, map_zero, map_zero]
  conv_lhs => rw [← sum_π_apply x, ← sum_π_apply y]
  conv_rhs => rw [← sum_π_apply x, ← sum_π_apply y]
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb ↦
    hhom a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))

noncomputable instance instBialgebra : Bialgebra K (GrH K H D) :=
  Bialgebra.mk' K (GrH K H D) counitGr_one counitGr_mul comulGr_one comulGr_mul

lemma comul_eq : (Coalgebra.comul (R := K) : GrH K H D →ₗ[K] _) = comulGr D := rfl

lemma counit_eq : (Coalgebra.counit (R := K) : GrH K H D →ₗ[K] K) = counitGr D := rfl

lemma counitGr_apply (x : GrH K H D) :
    counitGr D x = Coalgebra.counit (R := K) (π D 0 x).toH := rfl

@[simp]
lemma counitGr_π_zero (x : GrH K H D) : counitGr D (π D 0 x) = counitGr D x := by
  rw [counitGr_apply, π_π_self, ← counitGr_apply]

lemma counitGr_π_of_pos {n : ℕ} (hn : 0 < n) (x : GrH K H D) : counitGr D (π D n x) = 0 := by
  simp only [counitGr, LinearMap.comp_apply, π_π_ne hn.ne, map_zero]

lemma comulGr_π_one {x : GrH K H D} (hx : π D 1 x = x) :
    comulGr D x =
      TensorProduct.map (π D 1) (π D 0) (comulGr D x) +
        TensorProduct.map (π D 0) (π D 1) (comulGr D x) := by
  apply ext_π₂; intro i hi j hj
  have hcomp : ∀ p q : ℕ,
      TensorProduct.map (π D i) (π D j) (TensorProduct.map (π D p) (π D q) (comulGr D x)) =
        TensorProduct.map (π D i ∘ₗ π D p) (π D j ∘ₗ π D q) (comulGr D x) := fun p q ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rw [map_add, hcomp 1 0, hcomp 0 1]
  by_cases h10 : i = 1 ∧ j = 0
  · rcases h10 with ⟨rfl, rfl⟩
    rw [π_comp_π_self, π_comp_π_self, π_comp_π_ne (by decide : 1 ≠ 0),
      TensorProduct.map_zero_left, LinearMap.zero_apply, add_zero]
  · by_cases h01 : i = 0 ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩
      rw [π_comp_π_self, π_comp_π_self, π_comp_π_ne (by decide : 0 ≠ 1),
        TensorProduct.map_zero_left, LinearMap.zero_apply, zero_add]
    · have hij : i + j ≠ 1 := by omega
      rw [map_π_comulGr hi hj, ← hx, π_π_ne hij, map_zero, map_zero]
      have h1 : TensorProduct.map (π D i ∘ₗ π D 1) (π D j ∘ₗ π D 0) (comulGr D (π D 1 x)) = 0 := by
        by_cases hi1 : i = 1
        · have hj0 : j ≠ 0 := fun h ↦ h10 ⟨hi1, h⟩
          rw [π_comp_π_ne hj0, TensorProduct.map_zero_right, LinearMap.zero_apply]
        · rw [π_comp_π_ne hi1, TensorProduct.map_zero_left, LinearMap.zero_apply]
      have h2 : TensorProduct.map (π D i ∘ₗ π D 0) (π D j ∘ₗ π D 1) (comulGr D (π D 1 x)) = 0 := by
        by_cases hi0 : i = 0
        · have hj1 : j ≠ 1 := fun h ↦ h01 ⟨hi0, h⟩
          rw [π_comp_π_ne hj1, TensorProduct.map_zero_right, LinearMap.zero_apply]
        · rw [π_comp_π_ne hi0, TensorProduct.map_zero_left, LinearMap.zero_apply]
      rw [h1, h2, add_zero]

end GrH

end GradedSpace

end NicholsAlgebra
