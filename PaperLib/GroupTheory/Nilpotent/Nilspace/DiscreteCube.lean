module

public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
public import Mathlib.Algebra.Group.Pi.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort

/-!
# Discrete Cubes, Cube Morphisms, Faces, Gray Order, and Alternating Cube Products

Develops the combinatorial foundation for discrete $n$-cubes $\{0, 1\}^n$ (`Fin n → Bool`),
bridging with `PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube` and
`PaperLib.Combinatorics.CubicalComplex.Subcube`.

## Main definitions

* `PaperLib.DiscreteCube.zero`, `PaperLib.DiscreteCube.one`, `PaperLib.DiscreteCube.basis`,
  `PaperLib.DiscreteCube.support`, `PaperLib.DiscreteCube.weight`: distinguished vertices
  $0^n, 1^n$, standard basis vectors, support, and Hamming weight on `Fin n → Bool`.
* `PaperLib.DiscreteCube.IsMorph`, `PaperLib.DiscreteCube.Hom`,
  `PaperLib.DiscreteCube.Hom.coordSet`, `PaperLib.DiscreteCube.Hom.activeCoords`: discrete-cube
  morphisms as restrictions of affine homomorphisms $\mathbb{Z}^m \to \mathbb{Z}^n$ and active
  output coordinate sets.
* `PaperLib.DiscreteCube.CubeEquiv`, `PaperLib.DiscreteCube.CubeEquiv.reflectionCount`: the
  automorphism group of $\{0, 1\}^n$ and reflection count.
* `PaperLib.DiscreteCube.Hom.IsFaceMap`, `PaperLib.DiscreteCube.faceMap`,
  `PaperLib.DiscreteCube.upperFace`, `PaperLib.DiscreteCube.lowerFacet`: $m$-face maps,
  canonical order-preserving face maps $\phi_F$, upper faces $F(v)$, and lower facets.
* `PaperLib.DiscreteCube.slice`, `PaperLib.DiscreteCube.Adjacent`, `PaperLib.DiscreteCube.concat`,
  `PaperLib.DiscreteCube.arrow`, `PaperLib.DiscreteCube.grayOrder`,
  `PaperLib.DiscreteCube.grayEquiv`, `PaperLib.DiscreteCube.grayTerm`,
  `PaperLib.DiscreteCube.cubeSign`, `PaperLib.DiscreteCube.addCubeSign`: slices, concatenation,
  $k$-arrows, reflected Gray code, and the alternating cube product $\sigma_n$.

## Main results

* `PaperLib.DiscreteCube.isMorph_iff`, `PaperLib.DiscreteCube.Hom.injective_iff`:
  coordinatewise characterization and injectivity of discrete-cube morphisms.
* `PaperLib.DiscreteCube.CubeEquiv.exists_perm_xor`,
  `PaperLib.DiscreteCube.CubeEquiv.negOnePow_weight`: structure and parity law for discrete-cube
  automorphisms.
* `PaperLib.DiscreteCube.Hom.isFaceMap_iff_card_coordSet_eq_one`,
  `PaperLib.DiscreteCube.isFaceMap_faceMap`: characterization and realization of $m$-face maps.
* `PaperLib.DiscreteCube.cubeSign_concat`, `PaperLib.DiscreteCube.cubeSign_ofAdd_eq_addCubeSign`,
  `PaperLib.DiscreteCube.addCubeSign_comp_cubeEquiv`,
  `PaperLib.DiscreteCube.cubeSign_eq_gray_prod`: telescoping, additive sign, equivariance, and
  Gray-order expansion of alternating cube products.

## References

* B. Host and B. Kra, *Parallelepipeds, nilpotent groups and Gowers norms*, Bull. Soc. Math.
  France 136 (2008), no. 3, 405–437. DOI: `10.24033/bsmf.2561`.
* O. Antolín Camarena and B. Szegedy, *Nilspaces, nilmanifolds and their morphisms*, preprint
  (2010), `arXiv:1009.3825`.
* P. Candela, *Notes on nilspaces: algebraic aspects*, Discrete Anal. (2017), Paper No. 15, 59 pp.
  DOI: `10.19086/da.2419`.
* B. Host and B. Kra, *Nilpotent Structures in Ergodic Theory*, Mathematical Surveys and
  Monographs 236, AMS, 2018. DOI: `10.1090/surv/236`.
-/

public section

namespace PaperLib.DiscreteCube

section Vertices

/-- The all-false origin vertex `0^n` of the discrete `n`-cube. -/
@[expose] def zero (n : ℕ) : Fin n → Bool := fun _ ↦ false

theorem zero_def (n : ℕ) : zero n = fun _ ↦ false := rfl

@[simp, grind =]
theorem zero_apply (n : ℕ) (i : Fin n) : zero n i = false := rfl

/-- The all-true opposite vertex `1^n` of the discrete `n`-cube. -/
@[expose] def one (n : ℕ) : Fin n → Bool := fun _ ↦ true

theorem one_def (n : ℕ) : one n = fun _ ↦ true := rfl

@[simp, grind =]
theorem one_apply (n : ℕ) (i : Fin n) : one n i = true := rfl

theorem zero_ne_one {n : ℕ} (hn : 0 < n) : zero n ≠ one n := by
  intro h
  have := congr_fun h ⟨0, hn⟩
  simp at this

/-- The `i`-th standard basis vertex `e_i` of `{0, 1}^n`, equal to `true` only at `i`. -/
@[expose] def basis {n : ℕ} (i : Fin n) : Fin n → Bool := fun j ↦ decide (j = i)

theorem basis_def {n : ℕ} (i : Fin n) : basis i = fun j ↦ decide (j = i) := rfl

@[simp, grind =]
theorem basis_apply {n : ℕ} (i j : Fin n) : basis i j = decide (j = i) := rfl

theorem basis_self {n : ℕ} (i : Fin n) : basis i i = true := by simp

theorem basis_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : basis i j = false := by simp [h]

/-- Support `supp(v) = {i : Fin n | v i = true}` of a cube vertex. -/
@[expose] def support {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i = true

theorem support_def {n : ℕ} (v : Fin n → Bool) :
    support v = Finset.univ.filter fun i ↦ v i = true := rfl

@[simp, grind =]
theorem mem_support_iff {n : ℕ} {v : Fin n → Bool} {i : Fin n} :
    i ∈ support v ↔ v i = true := by
  simp [support_def]

@[simp]
theorem support_zero (n : ℕ) : support (zero n) = ∅ := by ext i; simp

@[simp]
theorem support_one (n : ℕ) : support (one n) = Finset.univ := by ext i; simp

@[simp]
theorem support_basis {n : ℕ} (i : Fin n) : support (basis i) = {i} := by
  ext j; simp [eq_comm]

theorem support_inj {n : ℕ} {u v : Fin n → Bool} (h : support u = support v) : u = v := by
  ext i
  have hi : i ∈ support u ↔ i ∈ support v := by rw [h]
  rw [mem_support_iff, mem_support_iff] at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- Hamming weight `|v|` of a vertex `v : Fin n → Bool`. -/
@[expose] def weight {n : ℕ} (v : Fin n → Bool) : ℕ := (support v).card

theorem weight_def {n : ℕ} (v : Fin n → Bool) : weight v = (support v).card := rfl

@[simp]
theorem weight_zero (n : ℕ) : weight (zero n) = 0 := by simp [weight_def]

@[simp]
theorem weight_one (n : ℕ) : weight (one n) = n := by simp [weight_def]

@[simp]
theorem weight_basis {n : ℕ} (i : Fin n) : weight (basis i) = 1 := by simp [weight_def]

theorem weight_le {n : ℕ} (v : Fin n → Bool) : weight v ≤ n := by
  simpa [weight_def] using Finset.card_le_univ (support v)

@[simp]
theorem weight_eq_zero_iff {n : ℕ} {v : Fin n → Bool} : weight v = 0 ↔ v = zero n := by
  rw [weight_def, Finset.card_eq_zero]
  exact ⟨fun h ↦ support_inj (h.trans (support_zero n).symm), fun h ↦ h ▸ support_zero n⟩

@[simp]
theorem weight_eq_self_iff {n : ℕ} {v : Fin n → Bool} : weight v = n ↔ v = one n := by
  rw [weight_def]
  constructor
  · intro h
    have hs : support v = Finset.univ :=
      Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin n).symm)
    exact support_inj (hs.trans (support_one n).symm)
  · rintro rfl; simp

@[simp]
theorem weight_snoc {n : ℕ} (v : Fin n → Bool) (b : Bool) :
    weight (Fin.snoc v b) = weight v + b.toNat := by
  rw [weight_def, weight_def]
  let f : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have himg : support (Fin.snoc v b) =
      if b = true then insert (Fin.last n) ((support v).map f) else (support v).map f := by
    ext j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · cases hb : b <;> simp [f, Fin.castSucc_ne_last]
    · cases hb : b <;> simp [f, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  rw [himg]
  cases b with
  | false => simp [Finset.card_map]
  | true =>
    have hnotin : Fin.last n ∉ (support v).map f := by
      simp [f, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
    simp [Finset.card_insert_of_notMem hnotin, Finset.card_map]

theorem ofBoolVec_le_of_support_subset {n : ℕ} {u v : Fin n → Bool}
    (h : support u ⊆ support v) : PaperLib.Nat.ofBoolVec u ≤ PaperLib.Nat.ofBoolVec v :=
  PaperLib.Nat.ofBoolVec_mono fun _ hr ↦ mem_support_iff.mp (h (mem_support_iff.mpr hr))

theorem ofBoolVec_injective {n : ℕ} : Function.Injective (@PaperLib.Nat.ofBoolVec n) := by
  intro u v h
  have := congrArg (PaperLib.Nat.binVec n) h
  simpa using this

end Vertices

section Morphisms

/-- Predicate characterizing discrete-cube morphisms `φ : {0, 1}^m → {0, 1}^n` as restrictions
of affine homomorphisms `ℤ^m → ℤ^n`. -/
@[expose] def IsMorph {m n : ℕ} (φ : (Fin m → Bool) → (Fin n → Bool)) : Prop :=
  ∃ (L : (Fin m → ℤ) →+ (Fin n → ℤ)) (t : Fin n → ℤ),
    ∀ v : Fin m → Bool, (fun j ↦ ((φ v j).toNat : ℤ)) = L (fun i ↦ ((v i).toNat : ℤ)) + t

theorem isMorph_def {m n : ℕ} (φ : (Fin m → Bool) → (Fin n → Bool)) :
    IsMorph φ =
      ∃ (L : (Fin m → ℤ) →+ (Fin n → ℤ)) (t : Fin n → ℤ),
        ∀ v : Fin m → Bool, (fun j ↦ ((φ v j).toNat : ℤ)) = L (fun i ↦ ((v i).toNat : ℤ)) + t :=
  rfl

private lemma sum_subset_eq_zero_or {m : ℕ} (w : Fin m → ℤ) {d : ℤ} (_hd : d ≠ 0)
    (hw : ∀ S : Finset (Fin m), ∑ i ∈ S, w i = 0 ∨ ∑ i ∈ S, w i = d) :
    (∀ i, w i = 0) ∨ ∃ i₀ : Fin m, w i₀ = d ∧ ∀ i ≠ i₀, w i = 0 := by
  have hsingle : ∀ i, w i = 0 ∨ w i = d := fun i ↦ by simpa using hw {i}
  by_cases hall : ∀ i, w i = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hi₀d : w i₀ = d := (hsingle i₀).resolve_left hi₀
    refine Or.inr ⟨i₀, hi₀d, fun i hne ↦ ?_⟩
    rcases hsingle i with h0 | hdi
    · exact h0
    · have hpair := hw {i₀, i}
      rw [Finset.sum_pair hne.symm, hi₀d, hdi] at hpair
      omega

/-- Coordinatewise characterization of discrete-cube morphisms: each output coordinate `φ v j`
is either constant or `v i ^^ k` for some `i : Fin m` and `k : Bool`. -/
theorem isMorph_iff {m n : ℕ} {φ : (Fin m → Bool) → (Fin n → Bool)} :
    IsMorph φ ↔
      ∀ j : Fin n, (∃ b : Bool, ∀ v, φ v j = b) ∨
        ∃ (i : Fin m) (k : Bool), ∀ v, φ v j = (v i ^^ k) := by
  constructor
  · rintro ⟨L, t, hL⟩ j
    have h0 := congr_fun (hL (zero m)) j
    simp only [zero_apply, Bool.toNat_false, Nat.cast_zero, Pi.add_apply] at h0
    have hL0 : L (fun _ : Fin m ↦ 0) = 0 := map_zero L
    rw [hL0, Pi.zero_apply, zero_add] at h0
    let w : Fin m → ℤ := fun i ↦ L (fun r ↦ if r = i then 1 else 0) j
    have hval : ∀ v : Fin m → Bool, ((φ v j).toNat : ℤ) =
        ∑ i ∈ support v, w i + ((φ (zero m) j).toNat : ℤ) := by
      intro v
      have hv : (fun i ↦ ((v i).toNat : ℤ)) =
          ∑ i ∈ support v, (fun r ↦ if r = i then (1 : ℤ) else 0) := by
        ext r
        simp only [Finset.sum_apply, Finset.sum_ite_eq, mem_support_iff]
        cases v r <;> simp
      have hLj := congr_fun (hL v) j
      simp only [hv, map_sum, Pi.add_apply, Finset.sum_apply, ← h0] at hLj
      exact hLj
    let d : ℤ := if φ (zero m) j then -1 else 1
    have hdne : d ≠ 0 := by cases h0j : φ (zero m) j <;> simp [d, h0j]
    have hwS : ∀ S : Finset (Fin m), ∑ i ∈ S, w i = 0 ∨ ∑ i ∈ S, w i = d := by
      intro S
      let v : Fin m → Bool := fun i ↦ decide (i ∈ S)
      have hSv : support v = S := by ext i; simp [v]
      have hv := hval v
      rw [hSv] at hv
      cases h0j : φ (zero m) j <;> cases hfv : φ v j <;> simp [d, h0j, hfv] at hv ⊢ <;> omega
    rcases sum_subset_eq_zero_or w hdne hwS with hall | ⟨i₀, hi₀d, huniq⟩
    · refine Or.inl ⟨φ (zero m) j, fun v ↦ ?_⟩
      have hv := hval v
      simp only [hall, Finset.sum_const_zero, zero_add] at hv
      cases h1 : φ v j <;> cases h2 : φ (zero m) j <;> simp [h1, h2] at hv ⊢
    · refine Or.inr ⟨i₀, φ (zero m) j, fun v ↦ ?_⟩
      have hv := hval v
      by_cases hvi : v i₀ = true
      · have hsum : ∑ i ∈ support v, w i = d := by
          have hmem : i₀ ∈ support v := mem_support_iff.mpr hvi
          rw [← Finset.add_sum_erase _ _ hmem, hi₀d,
            Finset.sum_eq_zero fun i hi ↦ huniq i (Finset.ne_of_mem_erase hi), add_zero]
        rw [hsum] at hv
        cases h0j : φ (zero m) j <;> cases hfv : φ v j <;> simp [d, h0j, hfv, hvi] at hv ⊢
      · have hvi' : v i₀ = false := Bool.eq_false_iff.mpr hvi
        have hsum : ∑ i ∈ support v, w i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ huniq i fun heq ↦ by
            subst heq; rw [mem_support_iff, hvi'] at hi; cases hi
        rw [hsum, zero_add] at hv
        cases h0j : φ (zero m) j <;> cases hfv : φ v j <;> simp [h0j, hfv, hvi'] at hv ⊢
  · intro h
    choose Lf tf hLj using fun j : Fin n ↦ show
        ∃ (f : (Fin m → ℤ) →+ ℤ) (c : ℤ),
          ∀ v : Fin m → Bool, ((φ v j).toNat : ℤ) = f (fun i ↦ ((v i).toNat : ℤ)) + c by
      rcases h j with ⟨b, hb⟩ | ⟨i, k, hk⟩
      · exact ⟨0, (b.toNat : ℤ), fun v ↦ by simp [hb v]⟩
      · cases k with
        | false => exact ⟨Pi.evalAddMonoidHom (fun _ : Fin m ↦ ℤ) i, 0, fun v ↦ by simp [hk v]⟩
        | true =>
          refine ⟨-(Pi.evalAddMonoidHom (fun _ : Fin m ↦ ℤ) i), 1, fun v ↦ ?_⟩
          cases hvi : v i <;> simp [hk v, hvi]
    exact ⟨AddMonoidHom.pi Lf, tf, fun v ↦ funext fun j ↦ hLj j v⟩

theorem isMorph_id (n : ℕ) : IsMorph (id : (Fin n → Bool) → (Fin n → Bool)) :=
  ⟨AddMonoidHom.id _, 0, fun _ ↦ by simp⟩

theorem isMorph_comp {m n p : ℕ} {ψ : (Fin n → Bool) → (Fin p → Bool)}
    {φ : (Fin m → Bool) → (Fin n → Bool)} (hψ : IsMorph ψ) (hφ : IsMorph φ) :
    IsMorph (ψ ∘ φ) := by
  rcases hψ with ⟨L₂, t₂, h₂⟩
  rcases hφ with ⟨L₁, t₁, h₁⟩
  refine ⟨L₂.comp L₁, L₂ t₁ + t₂, fun v ↦ ?_⟩
  simp only [Function.comp_apply, h₁ v, map_add, AddMonoidHom.comp_apply, h₂ (φ v), add_assoc]

theorem isMorph_const {m n : ℕ} (c : Fin n → Bool) :
    IsMorph (fun _ : Fin m → Bool ↦ c) :=
  ⟨0, fun j ↦ ((c j).toNat : ℤ), fun _ ↦ by simp⟩

/-- A discrete-cube morphism `{0, 1}^m → {0, 1}^n`. -/
@[ext]
structure Hom (m n : ℕ) where
  /-- Underlying map on cube vertices. -/
  toFun : (Fin m → Bool) → (Fin n → Bool)
  /-- Proof that the map restricts from an affine homomorphism `ℤ^m → ℤ^n`. -/
  isMorph' : IsMorph toFun

instance {m n : ℕ} : DFunLike (Hom m n) (Fin m → Bool) (fun _ ↦ Fin n → Bool) where
  coe := Hom.toFun
  coe_injective := fun a b h ↦ by cases a; cases b; cases h; rfl

@[simp]
theorem coe_mk {m n : ℕ} (f : (Fin m → Bool) → (Fin n → Bool)) (hf : IsMorph f) :
    ⇑(⟨f, hf⟩ : Hom m n) = f := rfl

/-- Identity morphism on `{0, 1}^n`. -/
@[expose] def Hom.id (n : ℕ) : Hom n n := ⟨_root_.id, isMorph_id n⟩

@[simp, grind =]
theorem Hom.id_apply (n : ℕ) (v : Fin n → Bool) : Hom.id n v = v := rfl

/-- Composition of discrete-cube morphisms. -/
@[expose] def Hom.comp {m n p : ℕ} (ψ : Hom n p) (φ : Hom m n) : Hom m p :=
  ⟨ψ ∘ φ, isMorph_comp ψ.isMorph' φ.isMorph'⟩

@[simp, grind =]
theorem Hom.comp_apply {m n p : ℕ} (ψ : Hom n p) (φ : Hom m n) (v : Fin m → Bool) :
    ψ.comp φ v = ψ (φ v) := rfl

/-- Constant discrete-cube morphism `{0, 1}^m → {0, 1}^n`. -/
@[expose] def Hom.const (m : ℕ) {n : ℕ} (c : Fin n → Bool) : Hom m n :=
  ⟨fun _ ↦ c, isMorph_const c⟩

@[simp, grind =]
theorem Hom.const_apply (m : ℕ) {n : ℕ} (c : Fin n → Bool) (v : Fin m → Bool) :
    Hom.const m c v = c := rfl

theorem Hom.isMorph {m n : ℕ} (φ : Hom m n) : IsMorph φ := φ.isMorph'

theorem Hom.coord_char {m n : ℕ} (φ : Hom m n) (j : Fin n) :
    (∃ b : Bool, ∀ v, φ v j = b) ∨ ∃ (i : Fin m) (k : Bool), ∀ v, φ v j = (v i ^^ k) :=
  isMorph_iff.mp φ.isMorph' j

/-- The set `J_φ(i)` of output coordinates of `φ : Hom m n` that vary with input coordinate
`i : Fin m`. -/
@[expose] def Hom.coordSet {m n : ℕ} (φ : Hom m n) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ φ (zero m) j ≠ φ (basis i) j

theorem Hom.coordSet_def {m n : ℕ} (φ : Hom m n) (i : Fin m) :
    φ.coordSet i = Finset.univ.filter fun j ↦ φ (zero m) j ≠ φ (basis i) j := rfl

@[simp, grind =]
theorem Hom.mem_coordSet_iff {m n : ℕ} (φ : Hom m n) {i : Fin m} {j : Fin n} :
    j ∈ φ.coordSet i ↔ φ (zero m) j ≠ φ (basis i) j := by
  simp [Hom.coordSet_def]

theorem Hom.mem_coordSet_iff_exists_xor {m n : ℕ} (φ : Hom m n) {i : Fin m} {j : Fin n} :
    j ∈ φ.coordSet i ↔ ∃ k : Bool, ∀ v, φ v j = (v i ^^ k) := by
  rw [Hom.mem_coordSet_iff]
  constructor
  · intro hne
    rcases φ.coord_char j with ⟨b, hb⟩ | ⟨i', k, hk⟩
    · exact absurd ((hb (zero m)).trans (hb (basis i)).symm) hne
    · by_cases hii' : i = i'
      · exact ⟨k, hii' ▸ hk⟩
      · have h0 := hk (zero m)
        have hb := hk (basis i)
        have hfalse : basis i i' = false := basis_ne (fun h ↦ hii' h.symm)
        rw [zero_apply, Bool.false_xor] at h0
        rw [hfalse, Bool.false_xor] at hb
        exact absurd (h0.trans hb.symm) hne
  · rintro ⟨k, hk⟩
    simp [hk (zero m), hk (basis i)]

theorem Hom.disjoint_coordSet {m n : ℕ} (φ : Hom m n) {i₁ i₂ : Fin m} (h : i₁ ≠ i₂) :
    Disjoint (φ.coordSet i₁) (φ.coordSet i₂) := by
  rw [Finset.disjoint_left]
  intro j h₁ h₂
  obtain ⟨k₁, hk₁⟩ := (φ.mem_coordSet_iff_exists_xor).mp h₁
  obtain ⟨k₂, hk₂⟩ := (φ.mem_coordSet_iff_exists_xor).mp h₂
  have h0 : k₁ = k₂ := by simpa using (hk₁ (zero m)).symm.trans (hk₂ (zero m))
  have hb₁ := hk₁ (basis i₁)
  have hb₂ := hk₂ (basis i₁)
  rw [basis_self, Bool.true_xor] at hb₁
  rw [basis_ne (fun heq ↦ h heq.symm), Bool.false_xor] at hb₂
  have h1 : (!k₁) = k₂ := hb₁.symm.trans hb₂
  cases k₁ <;> simp_all

/-- The active output coordinates `J_φ = ⋃ i, J_φ(i)` on which `φ` is non-constant. -/
@[expose] def Hom.activeCoords {m n : ℕ} (φ : Hom m n) : Finset (Fin n) :=
  Finset.univ.biUnion φ.coordSet

theorem Hom.activeCoords_def {m n : ℕ} (φ : Hom m n) :
    φ.activeCoords = Finset.univ.biUnion φ.coordSet := rfl

@[grind =]
theorem Hom.mem_activeCoords_iff {m n : ℕ} (φ : Hom m n) {j : Fin n} :
    j ∈ φ.activeCoords ↔ ∃ i : Fin m, j ∈ φ.coordSet i := by
  simp [Hom.activeCoords_def]

theorem Hom.sum_card_coordSet_eq {m n : ℕ} (φ : Hom m n) :
    ∑ i : Fin m, (φ.coordSet i).card = φ.activeCoords.card := by
  rw [Hom.activeCoords_def, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  exact φ.disjoint_coordSet hne

theorem Hom.const_of_notMem_activeCoords {m n : ℕ} (φ : Hom m n) {j : Fin n}
    (hj : j ∉ φ.activeCoords) : ∀ v : Fin m → Bool, φ v j = φ (zero m) j := by
  rcases φ.coord_char j with ⟨b, hb⟩ | ⟨i, k, hk⟩
  · intro v; rw [hb v, hb (zero m)]
  · exfalso
    exact hj ((φ.mem_activeCoords_iff).mpr ⟨i, (φ.mem_coordSet_iff_exists_xor).mpr ⟨k, hk⟩⟩)

/-- A discrete-cube morphism `φ : Hom m n` is injective iff every `J_φ(i)` is nonempty. -/
theorem Hom.injective_iff {m n : ℕ} (φ : Hom m n) :
    Function.Injective φ ↔ ∀ i : Fin m, (φ.coordSet i).Nonempty := by
  constructor
  · intro hinj i
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have heq : φ (zero m) = φ (basis i) := by
      ext j
      by_contra hdiff
      have hj : j ∈ φ.coordSet i := (φ.mem_coordSet_iff).mpr hdiff
      rw [hne] at hj
      simp at hj
    have := congr_fun (hinj heq) i
    simp at this
  · intro hne u v huv
    ext i
    obtain ⟨j, hj⟩ := hne i
    obtain ⟨k, hk⟩ := (φ.mem_coordSet_iff_exists_xor).mp hj
    have hjk := (hk u).symm.trans ((congr_fun huv j).trans (hk v))
    cases hu : u i <;> cases hv : v i <;> cases k <;> simp_all

theorem Hom.le_of_injective {m n : ℕ} (φ : Hom m n) (h : Function.Injective φ) : m ≤ n := by
  have hne := φ.injective_iff.mp h
  calc
    m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (φ.coordSet i).card :=
      Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hne i)
    _ = φ.activeCoords.card := φ.sum_card_coordSet_eq
    _ ≤ n := by simpa using Finset.card_le_univ φ.activeCoords

end Morphisms

section Automorphisms

/-- An automorphism of the discrete `n`-cube `{0, 1}^n`: a bijection preserving affine cube
structure. -/
@[ext]
structure CubeEquiv (n : ℕ) extends (Fin n → Bool) ≃ (Fin n → Bool) where
  /-- Proof that the forward map is a discrete-cube morphism. -/
  isMorph_toFun : IsMorph toEquiv

instance {n : ℕ} : EquivLike (CubeEquiv n) (Fin n → Bool) (Fin n → Bool) where
  coe θ := θ.toEquiv
  inv θ := θ.toEquiv.symm
  left_inv θ := θ.toEquiv.left_inv
  right_inv θ := θ.toEquiv.right_inv
  coe_injective' θ₁ θ₂ h _ := by
    cases θ₁; cases θ₂; congr 1
    exact Equiv.coe_fn_injective h

/-- Underlying discrete-cube morphism of a `CubeEquiv`. -/
@[expose] def CubeEquiv.toHom {n : ℕ} (θ : CubeEquiv n) : Hom n n :=
  ⟨θ, θ.isMorph_toFun⟩

@[simp]
theorem CubeEquiv.toHom_apply {n : ℕ} (θ : CubeEquiv n) (v : Fin n → Bool) :
    θ.toHom v = θ v := rfl

/-- Each automorphism `θ : CubeEquiv n` acts on coordinates by permuting `[n]` and flipping a
subset of bits: `∃ σ : Equiv.Perm (Fin n), ∀ v j, θ v j = v (σ⁻¹ j) ^^ θ (zero n) j`. -/
theorem CubeEquiv.exists_perm_xor {n : ℕ} (θ : CubeEquiv n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ v j, θ v j = (v (σ⁻¹ j) ^^ θ (zero n) j) := by
  have hne : ∀ i : Fin n, (θ.toHom.coordSet i).Nonempty :=
    θ.toHom.injective_iff.mp θ.toEquiv.injective
  have hsum : ∑ i : Fin n, (θ.toHom.coordSet i).card ≤ n := by
    rw [θ.toHom.sum_card_coordSet_eq]
    simpa using Finset.card_le_univ θ.toHom.activeCoords
  have hcard : ∀ i : Fin n, (θ.toHom.coordSet i).card = 1 := fun i ↦ by
    have hge : ∀ r : Fin n, 1 ≤ (θ.toHom.coordSet r).card :=
      fun r ↦ Finset.card_pos.mpr (hne r)
    have hsingle := Finset.single_le_sum (f := fun r ↦ (θ.toHom.coordSet r).card - 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hsub : ∑ r : Fin n, ((θ.toHom.coordSet r).card - 1) = 0 := by
      have hs1 : ∑ r : Fin n, (θ.toHom.coordSet r).card =
          ∑ r : Fin n, (((θ.toHom.coordSet r).card - 1) + 1) :=
        Finset.sum_congr rfl fun r _ ↦ have := hge r; by omega
      rw [hs1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum
      omega
    rw [hsub] at hsingle
    have hgei := hge i
    omega
  choose f hf using fun i ↦ Finset.card_eq_one.mp (hcard i)
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne_i
    have h1 : f i₁ ∈ θ.toHom.coordSet i₁ := by rw [hf i₁]; simp
    have h2 : f i₁ ∈ θ.toHom.coordSet i₂ := by rw [hf i₂, heq]; simp
    exact Finset.disjoint_left.mp (θ.toHom.disjoint_coordSet hne_i) h1 h2
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  refine ⟨σ, fun v j ↦ ?_⟩
  obtain ⟨i, hi⟩ := σ.surjective j
  have hjmem : j ∈ θ.toHom.coordSet i := by
    have : f i = j := hi
    rw [hf i, this]; simp
  obtain ⟨k, hk⟩ := (θ.toHom.mem_coordSet_iff_exists_xor).mp hjmem
  have hk0 : k = θ (zero n) j := by simpa [Bool.xor_false] using (hk (zero n)).symm
  have hisig : i = σ⁻¹ j := (Equiv.eq_symm_apply σ).mpr hi
  rw [← θ.toHom_apply, hk v, ← hk0, hisig]

/-- The inverse of a discrete-cube automorphism is a discrete-cube morphism. -/
theorem CubeEquiv.isMorph_symm {n : ℕ} (θ : CubeEquiv n) : IsMorph θ.toEquiv.symm := by
  obtain ⟨σ, hσ⟩ := θ.exists_perm_xor
  rw [isMorph_iff]
  intro i
  right
  refine ⟨σ i, θ (zero n) (σ i), fun v ↦ ?_⟩
  have hinv := hσ (θ.toEquiv.symm v) (σ i)
  have heq : θ (θ.toEquiv.symm v) = v := θ.toEquiv.apply_symm_apply v
  change θ (θ.toEquiv.symm v) (σ i) = (θ.toEquiv.symm v (σ⁻¹ (σ i)) ^^ θ (zero n) (σ i)) at hinv
  have hsi : σ⁻¹ (σ i) = i := Equiv.symm_apply_apply σ i
  rw [heq, hsi] at hinv
  have := congrArg (· ^^ θ (zero n) (σ i)) hinv
  simpa [Bool.xor_assoc] using this.symm

instance {n : ℕ} : Group (CubeEquiv n) where
  one := ⟨Equiv.refl _, isMorph_id n⟩
  mul θ₁ θ₂ := ⟨θ₂.toEquiv.trans θ₁.toEquiv, by
    change IsMorph (⇑θ₁.toEquiv ∘ ⇑θ₂.toEquiv)
    exact isMorph_comp θ₁.isMorph_toFun θ₂.isMorph_toFun⟩
  inv θ := ⟨θ.toEquiv.symm, θ.isMorph_symm⟩
  mul_assoc _ _ _ := DFunLike.coe_injective rfl
  one_mul _ := DFunLike.coe_injective rfl
  mul_one _ := DFunLike.coe_injective rfl
  inv_mul_cancel a := DFunLike.coe_injective (funext fun v ↦ a.toEquiv.left_inv v)

@[simp, grind =]
theorem CubeEquiv.one_apply {n : ℕ} (v : Fin n → Bool) : (1 : CubeEquiv n) v = v := rfl

@[simp, grind =]
theorem CubeEquiv.mul_apply {n : ℕ} (θ₁ θ₂ : CubeEquiv n) (v : Fin n → Bool) :
    (θ₁ * θ₂) v = θ₁ (θ₂ v) := rfl

@[simp, grind =]
theorem CubeEquiv.inv_apply {n : ℕ} (θ : CubeEquiv n) (v : Fin n → Bool) :
    (θ⁻¹ : CubeEquiv n) v = θ.toEquiv.symm v := rfl

/-- Number `r(θ) = |θ(0^n)|` of coordinate reflections performed by `θ : CubeEquiv n`. -/
@[expose] def CubeEquiv.reflectionCount {n : ℕ} (θ : CubeEquiv n) : ℕ := weight (θ (zero n))

theorem CubeEquiv.reflectionCount_def {n : ℕ} (θ : CubeEquiv n) :
    θ.reflectionCount = weight (θ (zero n)) := rfl

private lemma negOnePow_bool_xor (a b : Bool) :
    (-1 : ℤ) ^ (a ^^ b).toNat = (-1 : ℤ) ^ a.toNat * (-1 : ℤ) ^ b.toNat := by
  cases a <;> cases b <;> decide

private lemma negOnePow_weight_eq_prod :
    ∀ {n : ℕ} (v : Fin n → Bool), (-1 : ℤ) ^ weight v = ∏ i : Fin n, (-1 : ℤ) ^ (v i).toNat
  | 0, v => by
    have hv : v = zero 0 := funext fun i ↦ Fin.elim0 i
    simp [hv]
  | n + 1, v => by
    have hv : v = Fin.snoc (Fin.init v) (v (Fin.last n)) := (Fin.snoc_init_self v).symm
    conv_lhs => rw [hv, weight_snoc, pow_add]
    rw [negOnePow_weight_eq_prod (Fin.init v), Fin.prod_univ_castSucc]
    rfl

/-- Parity sign identity for cube automorphisms: `(-1)^{|θ v|} = (-1)^{r(θ)} * (-1)^{|v|}`. -/
theorem CubeEquiv.negOnePow_weight {n : ℕ} (θ : CubeEquiv n) (v : Fin n → Bool) :
    (-1 : ℤ) ^ weight (θ v) = (-1 : ℤ) ^ θ.reflectionCount * (-1 : ℤ) ^ weight v := by
  obtain ⟨σ, hσ⟩ := θ.exists_perm_xor
  rw [CubeEquiv.reflectionCount_def, negOnePow_weight_eq_prod (θ v),
    negOnePow_weight_eq_prod (θ (zero n)), negOnePow_weight_eq_prod v]
  have hprod : (∏ j : Fin n, (-1 : ℤ) ^ (θ v j).toNat) =
      ∏ j : Fin n, ((-1 : ℤ) ^ (θ (zero n) j).toNat * (-1 : ℤ) ^ (v (σ⁻¹ j)).toNat) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hσ v j, negOnePow_bool_xor, mul_comm]
  rw [hprod, Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv σ⁻¹ _ (fun i ↦ (-1 : ℤ) ^ (v i).toNat) fun _ ↦ rfl

/-- Complement automorphism `v ↦ (fun i ↦ !v i)` sending `0^n` to `1^n` and `1^n` to `0^n`. -/
@[expose] def CubeEquiv.complement (n : ℕ) : CubeEquiv n where
  toFun v i := !v i
  invFun v i := !v i
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  isMorph_toFun := isMorph_iff.mpr fun j ↦ Or.inr ⟨j, true, fun _ ↦ by simp⟩

@[simp, grind =]
theorem CubeEquiv.complement_apply (n : ℕ) (v : Fin n → Bool) (i : Fin n) :
    CubeEquiv.complement n v i = !v i := rfl

@[simp]
theorem CubeEquiv.complement_zero (n : ℕ) : CubeEquiv.complement n (zero n) = one n := by
  ext i; simp

@[simp]
theorem CubeEquiv.complement_one (n : ℕ) : CubeEquiv.complement n (one n) = zero n := by
  ext i; simp

/-- Coordinate-reflection automorphism flipping coordinate `i` (`v i ↦ !v i`). -/
@[expose] def CubeEquiv.flipCoord {n : ℕ} (i : Fin n) : CubeEquiv n where
  toFun v j := if j = i then !v j else v j
  invFun v j := if j = i then !v j else v j
  left_inv v := by ext j; by_cases h : j = i <;> simp [h]
  right_inv v := by ext j; by_cases h : j = i <;> simp [h]
  isMorph_toFun := by
    rw [isMorph_iff]
    intro j
    right
    by_cases h : j = i
    · exact ⟨j, true, fun v ↦ by simp [h]⟩
    · exact ⟨j, false, fun v ↦ by simp [h]⟩

@[simp, grind =]
theorem CubeEquiv.flipCoord_apply {n : ℕ} (i : Fin n) (v : Fin n → Bool) (j : Fin n) :
    CubeEquiv.flipCoord i v j = if j = i then !v j else v j := rfl

/-- Coordinate-permutation automorphism induced by `σ : Equiv.Perm (Fin n)`. -/
@[expose] def CubeEquiv.perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : CubeEquiv n where
  toFun v j := v (σ⁻¹ j)
  invFun v j := v (σ j)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  isMorph_toFun := isMorph_iff.mpr fun j ↦ Or.inr ⟨σ⁻¹ j, false, fun _ ↦ by simp⟩

@[simp, grind =]
theorem CubeEquiv.perm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → Bool) (j : Fin n) :
    CubeEquiv.perm σ v j = v (σ⁻¹ j) := rfl

/-- Vertex-swap automorphism sending `u` to `one n` (`v i ↦ v i ^^ !(u i)`). -/
@[expose] def CubeEquiv.sendToOne {n : ℕ} (u : Fin n → Bool) : CubeEquiv n where
  toFun v i := v i ^^ !(u i)
  invFun v i := v i ^^ !(u i)
  left_inv v := funext fun i ↦ by cases hui : u i <;> cases hvi : v i <;> simp [hui, hvi]
  right_inv v := funext fun i ↦ by cases hui : u i <;> cases hvi : v i <;> simp [hui, hvi]
  isMorph_toFun := isMorph_iff.mpr fun j ↦ Or.inr ⟨j, !(u j), fun _ ↦ rfl⟩

@[simp, grind =]
theorem CubeEquiv.sendToOne_apply {n : ℕ} (u v : Fin n → Bool) (i : Fin n) :
    CubeEquiv.sendToOne u v i = (v i ^^ !(u i)) := rfl

@[simp]
theorem CubeEquiv.sendToOne_self {n : ℕ} (u : Fin n → Bool) :
    CubeEquiv.sendToOne u u = one n := by
  ext i; cases u i <;> simp

end Automorphisms

section Faces

/-- An `m`-face map into `{0, 1}^n` is an injective morphism whose image is the vertex set of
an `m`-dimensional `Subcube (Fin n)`. -/
@[expose] def Hom.IsFaceMap {m n : ℕ} (φ : Hom m n) : Prop :=
  Function.Injective φ ∧ ∃ c : Subcube (Fin n), c.dim = m ∧ Set.range φ = c.verts

theorem Hom.isFaceMap_def {m n : ℕ} (φ : Hom m n) :
    φ.IsFaceMap =
      (Function.Injective φ ∧ ∃ c : Subcube (Fin n), c.dim = m ∧ Set.range φ = c.verts) :=
  rfl

/-- Equivalence between `m`-face maps and morphisms satisfying `|J_φ(i)| = 1` for all `i`. -/
theorem Hom.isFaceMap_iff_card_coordSet_eq_one {m n : ℕ} (φ : Hom m n) :
    φ.IsFaceMap ↔ ∀ i : Fin m, (φ.coordSet i).card = 1 := by
  constructor
  · rintro ⟨hinj, c, hdim, hrange⟩ i
    have hhc := Subcube.isFiniteDim_of_finite c
    have hsum : φ.activeCoords.card = m := by
      have hfree_sub : c.freeSet ⊆ (φ.activeCoords : Set (Fin n)) := by
        intro j hj
        by_contra hnot
        have hconst : ∀ v, φ v j = φ (zero m) j := φ.const_of_notMem_activeCoords hnot
        obtain ⟨vl, hvl⟩ := hrange.symm ▸ c.lowerVertex_mem_verts
        obtain ⟨vu, hvu⟩ := hrange.symm ▸ c.upperVertex_mem_verts
        have h1 : c.lowerVertex j = φ (zero m) j := by rw [← hvl]; exact hconst vl
        have h2 : c.upperVertex j = φ (zero m) j := by rw [← hvu]; exact hconst vu
        rw [Subcube.mem_freeSet_iff] at hj
        simp only [hj, Subcube.lowerVertex_apply, Subcube.upperVertex_apply,
          Option.getD_none] at h1 h2
        exact Bool.false_ne_true (h1.trans h2.symm)
      have hactive_sub : (φ.activeCoords : Set (Fin n)) ⊆ c.freeSet := by
        intro j hj
        obtain ⟨i₀, hi₀⟩ := (φ.mem_activeCoords_iff).mp hj
        obtain ⟨k, hk⟩ := (φ.mem_coordSet_iff_exists_xor).mp hi₀
        rw [Subcube.mem_freeSet_iff]
        cases hcj : c j with
        | none => rfl
        | some b =>
          have h0 : φ (zero m) j = b := (hrange ▸ Set.mem_range_self (zero m)) j b hcj
          have hb : φ (basis i₀) j = b := (hrange ▸ Set.mem_range_self (basis i₀)) j b hcj
          have := (hk (zero m)).symm.trans h0
          have := (hk (basis i₀)).symm.trans hb
          cases k <;> simp_all
      have hseteq : (φ.activeCoords : Set (Fin n)) = c.freeSet :=
        Set.Subset.antisymm hactive_sub hfree_sub
      have hcard_c : φ.activeCoords.card = c.dim := by
        rw [← hhc.card_freeFinset]
        exact congrArg Finset.card
          (Finset.coe_inj.mp (hseteq.trans (Subcube.coe_freeFinset hhc).symm))
      exact hcard_c.trans hdim
    have hge : ∀ r : Fin m, 1 ≤ (φ.coordSet r).card :=
      fun r ↦ Finset.card_pos.mpr ((φ.injective_iff.mp hinj) r)
    rw [← φ.sum_card_coordSet_eq] at hsum
    have hsub : ∑ r : Fin m, ((φ.coordSet r).card - 1) = 0 := by
      have hs1 : ∑ r : Fin m, (φ.coordSet r).card =
          ∑ r : Fin m, (((φ.coordSet r).card - 1) + 1) :=
        Finset.sum_congr rfl fun r _ ↦ have := hge r; by omega
      rw [hs1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum
      omega
    have := Finset.single_le_sum (f := fun r ↦ (φ.coordSet r).card - 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hgei := hge i
    omega
  · intro hcard
    have hinj : Function.Injective φ :=
      φ.injective_iff.mpr fun i ↦ Finset.card_pos.mp (by rw [hcard i]; omega)
    refine ⟨hinj, ?_⟩
    choose f hf using fun i ↦ Finset.card_eq_one.mp (hcard i)
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 : f i₁ ∈ φ.coordSet i₁ := by rw [hf i₁]; simp
      have h2 : f i₁ ∈ φ.coordSet i₂ := by rw [hf i₂, heq]; simp
      exact Finset.disjoint_left.mp (φ.disjoint_coordSet hne) h1 h2
    let S : Finset (Fin n) := Finset.univ.image f
    let Q : Finset (Fin n) := Sᶜ
    let b : Q → Bool := fun j ↦ φ (zero m) j.1
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective Finset.univ hfinj, Finset.card_univ, Fintype.card_fin]
    have hQcard : Q.card = n - m := by
      have hSc : Q.card + S.card = n := by simp [Q, Fintype.card_fin]
      omega
    have hactive : φ.activeCoords = S := by
      ext j
      simp only [Hom.mem_activeCoords_iff, S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_singleton.mp (hf i ▸ hi)).symm⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, by rw [hf i, ← hi]; simp⟩⟩
    have hrange : Set.range φ = {x : Fin n → Bool | ∀ j : Q, x j.1 = b j} := by
      ext x
      simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.forall, b]
      constructor
      · rintro ⟨v, rfl⟩ j hj
        exact φ.const_of_notMem_activeCoords (hactive ▸ Finset.mem_compl.mp hj) v
      · intro hx
        choose g hg using fun i ↦ (φ.mem_coordSet_iff_exists_xor).mp
          (show f i ∈ φ.coordSet i by rw [hf i]; simp)
        refine ⟨fun i ↦ (x (f i) ^^ g i), funext fun j ↦ ?_⟩
        by_cases hj : j ∈ S
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
          rw [hg i]
          cases g i <;> cases x (f i) <;> simp
        · have hjQ : j ∈ Q := Finset.mem_compl.mpr hj
          rw [φ.const_of_notMem_activeCoords (hactive ▸ hj), ← hx j hjQ]
    obtain ⟨c, hc_dim, hc_verts⟩ :=
      (PaperLib.Subcube.exists_dim_eq_and_verts_eq_iff (φ.le_of_injective hinj) (Set.range φ)).mpr
        ⟨Q, b, hQcard, hrange⟩
    exact ⟨c, hc_dim, hc_verts.symm⟩

/-- Order isomorphism identifying `Fin c.dim` with the free coordinates of `c : Subcube (Fin n)`. -/
@[expose] noncomputable def faceOrderIso {n : ℕ} (c : Subcube (Fin n)) :
    Fin c.dim ≃o (Subcube.isFiniteDim_of_finite c).freeFinset :=
  Finset.orderIsoOfFin (Subcube.isFiniteDim_of_finite c).freeFinset
    (Subcube.isFiniteDim_of_finite c).card_freeFinset

/-- Underlying map of the canonical order-preserving face map onto `c : Subcube (Fin n)`. -/
@[expose] noncomputable def faceMapFun {n : ℕ} (c : Subcube (Fin n)) (v : Fin c.dim → Bool)
    (j : Fin n) : Bool :=
  if h : c j = none then
    v ((faceOrderIso c).symm ⟨j, (Subcube.mem_freeFinset_iff _).mpr h⟩)
  else c.lowerVertex j

theorem isMorph_faceMapFun {n : ℕ} (c : Subcube (Fin n)) : IsMorph (faceMapFun c) := by
  classical
  rw [isMorph_iff]
  intro j
  by_cases h : c j = none
  · right
    refine ⟨(faceOrderIso c).symm ⟨j, (Subcube.mem_freeFinset_iff _).mpr h⟩, false, fun v ↦ ?_⟩
    simp [faceMapFun, h]
  · left
    exact ⟨c.lowerVertex j, fun v ↦ by simp [faceMapFun, h]⟩

/-- Canonical order-preserving face map `φ_F : {0, 1}^{dim c} → {0, 1}^n` onto a subcube `c`. -/
@[expose] noncomputable def faceMap {n : ℕ} (c : Subcube (Fin n)) : Hom c.dim n :=
  ⟨faceMapFun c, isMorph_faceMapFun c⟩

theorem faceMap_apply {n : ℕ} (c : Subcube (Fin n)) (v : Fin c.dim → Bool) (j : Fin n) :
    faceMap c v j = faceMapFun c v j := rfl

theorem faceMap_apply_of_some {n : ℕ} (c : Subcube (Fin n)) {j : Fin n} {b : Bool}
    (hcj : c j = some b) (v : Fin c.dim → Bool) : faceMap c v j = b := by
  rw [faceMap_apply, faceMapFun]
  split_ifs with h
  · exact absurd (hcj.symm.trans h) (Option.some_ne_none b)
  · rw [Subcube.lowerVertex_apply, hcj, Option.getD_some]

theorem faceMap_apply_of_none {n : ℕ} (c : Subcube (Fin n)) {j : Fin n}
    (hcj : c j = none) (v : Fin c.dim → Bool) :
    faceMap c v j = v ((faceOrderIso c).symm ⟨j, (Subcube.mem_freeFinset_iff _).mpr hcj⟩) := by
  rw [faceMap_apply, faceMapFun]
  split_ifs
  rfl

theorem range_faceMap {n : ℕ} (c : Subcube (Fin n)) : Set.range (faceMap c) = c.verts := by
  ext x
  simp only [Set.mem_range, Subcube.mem_verts_iff]
  constructor
  · rintro ⟨v, rfl⟩ j b hcj
    exact faceMap_apply_of_some c hcj v
  · intro hx
    refine ⟨fun i ↦ x ((faceOrderIso c i).1), funext fun j ↦ ?_⟩
    cases hcj : c j with
    | some b => rw [faceMap_apply_of_some c hcj, hx j b hcj]
    | none => rw [faceMap_apply_of_none c hcj, OrderIso.apply_symm_apply]

theorem injective_faceMap {n : ℕ} (c : Subcube (Fin n)) : Function.Injective (faceMap c) := by
  intro u v huv
  ext i
  have hnone : c (faceOrderIso c i).1 = none :=
    (Subcube.mem_freeFinset_iff _).mp (faceOrderIso c i).2
  have h1 := congr_fun huv (faceOrderIso c i).1
  rw [faceMap_apply_of_none c hnone u, faceMap_apply_of_none c hnone v, Subtype.coe_eta,
    OrderIso.symm_apply_apply] at h1
  exact h1

theorem isFaceMap_faceMap {n : ℕ} (c : Subcube (Fin n)) : (faceMap c).IsFaceMap :=
  ⟨injective_faceMap c, c, rfl, range_faceMap c⟩

/-- The upper face `F(v) = {u | supp(v) ⊆ supp(u)}` of `{0, 1}^n` associated to `v`. -/
@[expose] def upperFace {n : ℕ} (v : Fin n → Bool) : Subcube (Fin n) :=
  ⟨fun i ↦ if v i then some true else none⟩

theorem upperFace_def {n : ℕ} (v : Fin n → Bool) :
    upperFace v = ⟨fun i ↦ if v i then some true else none⟩ := rfl

@[simp, grind =]
theorem upperFace_apply {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    upperFace v i = if v i then some true else none := rfl

theorem mem_verts_upperFace_iff {n : ℕ} {u v : Fin n → Bool} :
    u ∈ (upperFace v).verts ↔ support v ⊆ support u := by
  rw [Subcube.mem_verts_iff]
  constructor
  · intro hu i hi
    rw [mem_support_iff] at hi ⊢
    exact hu i true (by simp [hi])
  · intro hsub i b hvi
    cases hvi_b : v i with
    | false => simp [hvi_b] at hvi
    | true =>
      simp only [upperFace_apply, hvi_b, ite_true, Option.some.injEq] at hvi
      subst hvi
      exact mem_support_iff.mp (hsub (mem_support_iff.mpr hvi_b))

@[simp]
theorem freeSet_upperFace {n : ℕ} (v : Fin n → Bool) :
    (upperFace v).freeSet = {i : Fin n | v i = false} := by
  ext i; cases hvi : v i <;> simp [hvi]

@[simp]
theorem dim_upperFace {n : ℕ} (v : Fin n → Bool) :
    (upperFace v).dim = n - weight v := by
  have hc := Subcube.isFiniteDim_of_finite (upperFace v)
  rw [← hc.card_freeFinset]
  have hpart : hc.freeFinset = (support v)ᶜ := by
    ext i
    rw [Subcube.mem_freeFinset_iff, upperFace_apply, Finset.mem_compl, mem_support_iff]
    cases v i <;> simp
  rw [hpart, Finset.card_compl, Fintype.card_fin, weight_def]

@[simp]
theorem upperFace_zero (n : ℕ) : upperFace (zero n) = ⊤ := by ext i; simp

@[simp]
theorem upperFace_one (n : ℕ) : upperFace (one n) = Subcube.vertex (one n) := by ext i; simp

theorem upperFace_inter {n : ℕ} (u v : Fin n → Bool) :
    (upperFace u).inter (upperFace v) = upperFace (fun i ↦ u i || v i) := by
  ext i; cases hu : u i <;> cases hv : v i <;> simp [hu, hv]

theorem compatible_upperFace {n : ℕ} (u v : Fin n → Bool) :
    (upperFace u).Compatible (upperFace v) := by
  intro i b₁ b₂ h₁ h₂
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The codimension-`1` lower facet `{v : Fin n → Bool | v i = false}` containing `0^n`. -/
@[expose] noncomputable def lowerFacet {n : ℕ} (i : Fin n) : Subcube (Fin n) :=
  (⊤ : Subcube (Fin n)).facet i false

theorem lowerFacet_def {n : ℕ} (i : Fin n) :
    lowerFacet i = (⊤ : Subcube (Fin n)).facet i false := rfl

theorem mem_verts_lowerFacet_iff {n : ℕ} {i : Fin n} {v : Fin n → Bool} :
    v ∈ (lowerFacet i).verts ↔ v i = false := by
  rw [lowerFacet_def, ← PaperLib.Subcube.coe_hypercubeSlice_eq_verts_facet_top, Finset.mem_coe,
    PaperLib.Subcube.mem_hypercubeSlice_iff]

@[simp]
theorem dim_lowerFacet {n : ℕ} (i : Fin n) : (lowerFacet i).dim = n - 1 := by
  rw [lowerFacet_def, PaperLib.Subcube.dim_facet_top]

theorem zero_mem_lowerFacet {n : ℕ} (i : Fin n) : zero n ∈ (lowerFacet i).verts := by
  rw [mem_verts_lowerFacet_iff, zero_apply]

theorem exists_mem_lowerFacet_of_ne_one {n : ℕ} {v : Fin n → Bool} (hv : v ≠ one n) :
    ∃ i : Fin n, v ∈ (lowerFacet i).verts := by
  by_contra h
  push Not at h
  apply hv
  ext i
  exact Bool.eq_true_of_not_eq_false fun hvi ↦ h i (mem_verts_lowerFacet_iff.mpr hvi)

end Faces

section ConcatAndSign

/-- Coordinate slice `g(·, b)` of `f : (Fin (n + 1) → Bool) → α` fixing the last bit to `b`. -/
@[expose] def slice {n : ℕ} {α : Type*} (f : (Fin (n + 1) → Bool) → α) (b : Bool) :
    (Fin n → Bool) → α :=
  fun v ↦ f (Fin.snoc v b)

theorem slice_def {n : ℕ} {α : Type*} (f : (Fin (n + 1) → Bool) → α) (b : Bool) :
    slice f b = fun v ↦ f (Fin.snoc v b) := rfl

@[grind =]
theorem slice_apply {n : ℕ} {α : Type*} (f : (Fin (n + 1) → Bool) → α) (b : Bool)
    (v : Fin n → Bool) : slice f b v = f (Fin.snoc v b) := rfl

/-- Adjacency `f₁ ≺ f₂`: `slice f₁ true = slice f₂ false`. -/
@[expose] def Adjacent {n : ℕ} {α : Type*} (f₁ f₂ : (Fin (n + 1) → Bool) → α) : Prop :=
  slice f₁ true = slice f₂ false

theorem adjacent_def {n : ℕ} {α : Type*} (f₁ f₂ : (Fin (n + 1) → Bool) → α) :
    Adjacent f₁ f₂ = (slice f₁ true = slice f₂ false) := rfl

@[simp, grind =]
theorem adjacent_iff {n : ℕ} {α : Type*} {f₁ f₂ : (Fin (n + 1) → Bool) → α} :
    Adjacent f₁ f₂ ↔ slice f₁ true = slice f₂ false := Iff.rfl

/-- Concatenation of two maps on `{0, 1}^{n+1}`, taking `slice f₁ false` on `v_last = false`
and `slice f₂ true` on `v_last = true`. -/
@[expose] def concat {n : ℕ} {α : Type*} (f₁ f₂ : (Fin (n + 1) → Bool) → α) :
    (Fin (n + 1) → Bool) → α :=
  fun w ↦ if w (Fin.last n) then slice f₂ true (Fin.init w) else slice f₁ false (Fin.init w)

theorem concat_def {n : ℕ} {α : Type*} (f₁ f₂ : (Fin (n + 1) → Bool) → α) :
    concat f₁ f₂ =
      fun w ↦ if w (Fin.last n) then slice f₂ true (Fin.init w) else slice f₁ false (Fin.init w) :=
  rfl

@[simp]
theorem slice_concat_false {n : ℕ} {α : Type*} (f₁ f₂ : (Fin (n + 1) → Bool) → α) :
    slice (concat f₁ f₂) false = slice f₁ false := by
  ext v; simp [slice_apply, concat_def, Fin.init_snoc]

@[simp]
theorem slice_concat_true {n : ℕ} {α : Type*} (f₁ f₂ : (Fin (n + 1) → Bool) → α) :
    slice (concat f₁ f₂) true = slice f₂ true := by
  ext v; simp [slice_apply, concat_def, Fin.init_snoc]

/-- The `k`-arrow `⟨q₀, q₁⟩_k : {0, 1}^{n + k} → α`, taking `q₁ v` when `w = 1^k` and `q₀ v`
otherwise. -/
@[expose] def arrow {n : ℕ} (k : ℕ) {α : Type*} (q₀ q₁ : (Fin n → Bool) → α) :
    (Fin (n + k) → Bool) → α :=
  fun u ↦
    if (fun j : Fin k ↦ u (Fin.natAdd n j)) = one k then
      q₁ (fun i : Fin n ↦ u (Fin.castAdd k i))
    else
      q₀ (fun i : Fin n ↦ u (Fin.castAdd k i))

theorem arrow_def {n : ℕ} (k : ℕ) {α : Type*} (q₀ q₁ : (Fin n → Bool) → α) :
    arrow k q₀ q₁ = fun u ↦
      if (fun j : Fin k ↦ u (Fin.natAdd n j)) = one k then
        q₁ (fun i : Fin n ↦ u (Fin.castAdd k i))
      else
        q₀ (fun i : Fin n ↦ u (Fin.castAdd k i)) := rfl

@[simp]
theorem arrow_zero {n : ℕ} {α : Type*} (q₀ q₁ : (Fin n → Bool) → α) :
    arrow 0 q₀ q₁ = q₁ := by
  ext u
  have h1 : (fun j : Fin 0 ↦ u (Fin.natAdd n j)) = one 0 := funext fun x ↦ Fin.elim0 x
  simp [arrow_def, h1]

@[simp]
theorem slice_arrow_one_false {n : ℕ} {α : Type*} (q₀ q₁ : (Fin n → Bool) → α) :
    slice (arrow 1 q₀ q₁) false = q₀ := by
  ext v
  let sn : Fin (n + 1) → Bool := Fin.snoc v false
  have hne : (fun j : Fin 1 ↦ sn (Fin.natAdd n j)) ≠ one 1 := by
    intro h
    have h0 := congr_fun h 0
    have hl : (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [hl] at h0
    simp [sn] at h0
  change (if (fun j : Fin 1 ↦ sn (Fin.natAdd n j)) = one 1 then
    q₁ (fun i ↦ sn (Fin.castAdd 1 i)) else q₀ (fun i ↦ sn (Fin.castAdd 1 i))) = q₀ v
  rw [ite_eq_right (fun h ↦ absurd h hne)]
  congr 1; ext i; exact @Fin.snoc_castSucc n (fun _ ↦ Bool) false v i

@[simp]
theorem slice_arrow_one_true {n : ℕ} {α : Type*} (q₀ q₁ : (Fin n → Bool) → α) :
    slice (arrow 1 q₀ q₁) true = q₁ := by
  ext v
  let sn : Fin (n + 1) → Bool := Fin.snoc v true
  have heq : (fun j : Fin 1 ↦ sn (Fin.natAdd n j)) = one 1 := by
    ext j
    rw [Fin.eq_zero j]
    have hl : (Fin.natAdd n (0 : Fin 1) : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
    rw [hl]
    simp [sn]
  change (if (fun j : Fin 1 ↦ sn (Fin.natAdd n j)) = one 1 then
    q₁ (fun i ↦ sn (Fin.castAdd 1 i)) else q₀ (fun i ↦ sn (Fin.castAdd 1 i))) = q₁ v
  split_ifs
  congr 1; ext i; exact @Fin.snoc_castSucc n (fun _ ↦ Bool) true v i

/-- Reflected binary Gray order `γ_n : {0, 1}^n → [0, 2^n - 1]`. -/
@[expose] def grayOrder : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, v =>
    if v (Fin.last n) then 2 ^ (n + 1) - 1 - grayOrder (Fin.init v)
    else grayOrder (Fin.init v)

@[simp]
theorem grayOrder_zero_dim (v : Fin 0 → Bool) : grayOrder v = 0 := rfl

@[simp]
theorem grayOrder_snoc_false {n : ℕ} (v : Fin n → Bool) :
    grayOrder (Fin.snoc v false) = grayOrder v := by
  dsimp only [grayOrder]
  rw [Fin.snoc_last]
  exact congrArg grayOrder (@Fin.init_snoc n (fun _ ↦ Bool) false v)

@[simp]
theorem grayOrder_snoc_true {n : ℕ} (v : Fin n → Bool) :
    grayOrder (Fin.snoc v true) = 2 ^ (n + 1) - 1 - grayOrder v := by
  dsimp only [grayOrder]
  rw [Fin.snoc_last]
  exact congrArg (2 ^ (n + 1) - 1 - grayOrder ·) (@Fin.init_snoc n (fun _ ↦ Bool) true v)

@[simp]
theorem grayOrder_zero (n : ℕ) : grayOrder (zero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hinit : @Fin.init n (fun _ ↦ Bool) (zero (n + 1)) = zero n := rfl
    dsimp only [grayOrder]
    rw [zero_apply]
    exact (congrArg grayOrder hinit).trans ih

theorem grayOrder_lt {n : ℕ} (v : Fin n → Bool) : grayOrder v < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (if v (Fin.last n) then 2 ^ (n + 1) - 1 - grayOrder (Fin.init v)
      else grayOrder (Fin.init v)) < 2 ^ (n + 1)
    have hlt := ih (Fin.init v)
    rw [pow_succ']
    split_ifs <;> omega

theorem grayOrder_injective (n : ℕ) : Function.Injective (@grayOrder n) := by
  induction n with
  | zero => intro u v _; exact funext fun x ↦ Fin.elim0 x
  | succ n ih =>
    intro u v huv
    have hu := grayOrder_lt (Fin.init u)
    have hv := grayOrder_lt (Fin.init v)
    change (if u (Fin.last n) then 2 ^ (n + 1) - 1 - grayOrder (Fin.init u)
      else grayOrder (Fin.init u)) =
      (if v (Fin.last n) then 2 ^ (n + 1) - 1 - grayOrder (Fin.init v)
      else grayOrder (Fin.init v)) at huv
    rw [pow_succ'] at huv
    cases hul : u (Fin.last n) <;> cases hvl : v (Fin.last n) <;> rw [hul, hvl] at huv <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at huv
    · rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, ih huv, hul, hvl]
    · omega
    · omega
    · have hinit : grayOrder (Fin.init u) = grayOrder (Fin.init v) := by omega
      rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, ih hinit, hul, hvl]

/-- Canonical Gray-order bijection `{0, 1}^n ≃ Fin (2 ^ n)`. -/
@[expose] noncomputable def grayEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun v ↦ ⟨grayOrder v, grayOrder_lt v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ grayOrder_injective n (congrArg Fin.val h), by simp⟩)

@[simp]
theorem coe_grayEquiv_apply {n : ℕ} (v : Fin n → Bool) :
    (grayEquiv n v : ℕ) = grayOrder v := rfl

/-- Alternating Gray-code product `σ_n : ({0, 1}^n → G) → G` for a multiplicative group `G`. -/
@[expose] def cubeSign {G : Type*} [Group G] : ∀ {n : ℕ}, ((Fin n → Bool) → G) → G
  | 0, g => g (zero 0)
  | _ + 1, g => (cubeSign (slice g true))⁻¹ * cubeSign (slice g false)

@[simp]
theorem cubeSign_zero {G : Type*} [Group G] (g : (Fin 0 → Bool) → G) :
    cubeSign g = g (zero 0) := rfl

@[simp]
theorem cubeSign_succ {G : Type*} [Group G] {n : ℕ} (g : (Fin (n + 1) → Bool) → G) :
    cubeSign g = (cubeSign (slice g true))⁻¹ * cubeSign (slice g false) := rfl

@[simp]
theorem cubeSign_one_fun {G : Type*} [Group G] (n : ℕ) :
    cubeSign (1 : (Fin n → Bool) → G) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : slice (1 : (Fin (n + 1) → Bool) → G) false = 1 := rfl
    have h1 : slice (1 : (Fin (n + 1) → Bool) → G) true = 1 := rfl
    rw [cubeSign_succ, h0, h1, ih, inv_one, mul_one]

@[simp]
theorem cubeSign_const {G : Type*} [Group G] {n : ℕ} (hn : 0 < n) (c : G) :
    cubeSign (fun _ : Fin n → Bool ↦ c) = 1 := by
  rcases n with _ | n
  · cases hn
  · rw [cubeSign_succ]
    have h0 : slice (fun _ : Fin (n + 1) → Bool ↦ c) false = fun _ ↦ c := rfl
    have h1 : slice (fun _ : Fin (n + 1) → Bool ↦ c) true = fun _ ↦ c := rfl
    rw [h0, h1, inv_mul_cancel]

theorem cubeSign_concat {G : Type*} [Group G] {n : ℕ} {g₁ g₂ : (Fin (n + 1) → Bool) → G}
    (hadj : Adjacent g₁ g₂) :
    cubeSign (concat g₁ g₂) = cubeSign g₂ * cubeSign g₁ := by
  rw [cubeSign_succ, slice_concat_true, slice_concat_false, cubeSign_succ, cubeSign_succ]
  rw [adjacent_iff] at hadj
  rw [← hadj]
  group

/-- Additive alternating sum `σ_n(g) = ∑_{v} (-1)^{|v|} • g(v)` in an abelian group. -/
@[expose] def addCubeSign {A : Type*} [AddCommGroup A] {n : ℕ} (g : (Fin n → Bool) → A) : A :=
  ∑ v : Fin n → Bool, (-1 : ℤ) ^ weight v • g v

theorem addCubeSign_def {A : Type*} [AddCommGroup A] {n : ℕ} (g : (Fin n → Bool) → A) :
    addCubeSign g = ∑ v : Fin n → Bool, (-1 : ℤ) ^ weight v • g v := rfl

@[simp]
theorem addCubeSign_zero {A : Type*} [AddCommGroup A] (g : (Fin 0 → Bool) → A) :
    addCubeSign g = g (zero 0) := by
  rw [addCubeSign_def]
  have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {zero 0} := by
    ext v; simp [funext_iff]
  rw [hu, Finset.sum_singleton]
  simp

theorem addCubeSign_succ {A : Type*} [AddCommGroup A] {n : ℕ} (g : (Fin (n + 1) → Bool) → A) :
    addCubeSign g = addCubeSign (slice g false) - addCubeSign (slice g true) := by
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun w ↦ (Fin.init w, w (Fin.last n)),
      fun ⟨v, b⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last],
      fun w ↦ Fin.snoc_init_self w⟩
  have heq := Fintype.sum_equiv e (fun p ↦ (-1 : ℤ) ^ weight (e p) • g (e p))
    (fun v ↦ (-1 : ℤ) ^ weight v • g v) fun _ ↦ rfl
  rw [addCubeSign_def, ← heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, weight_snoc, Bool.toNat_true, Bool.toNat_false,
    pow_add, pow_one, mul_neg_one, neg_smul, slice_apply, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, addCubeSign_def, pow_zero, mul_one]
  abel

/-- Relation between multiplicative `cubeSign` and additive `addCubeSign`. -/
theorem cubeSign_ofAdd_eq_addCubeSign {A : Type*} [AddCommGroup A] {n : ℕ}
    (g : (Fin n → Bool) → A) :
    Multiplicative.toAdd (cubeSign (fun v ↦ Multiplicative.ofAdd (g v))) = addCubeSign g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cubeSign_succ, toAdd_mul, toAdd_inv]
    have h0 : slice (fun v ↦ Multiplicative.ofAdd (g v)) false =
        fun v ↦ Multiplicative.ofAdd (slice g false v) := rfl
    have h1 : slice (fun v ↦ Multiplicative.ofAdd (g v)) true =
        fun v ↦ Multiplicative.ofAdd (slice g true v) := rfl
    rw [h0, h1, ih (slice g true), ih (slice g false), addCubeSign_succ, sub_eq_neg_add]

/-- Automorphism equivariance of `addCubeSign`: `σ_n(f ∘ θ) = (-1)^{r(θ)} • σ_n(f)`. -/
theorem addCubeSign_comp_cubeEquiv {A : Type*} [AddCommGroup A] {n : ℕ}
    (f : (Fin n → Bool) → A) (θ : CubeEquiv n) :
    addCubeSign (f ∘ θ) = (-1 : ℤ) ^ θ.reflectionCount • addCubeSign f := by
  rw [addCubeSign_def, addCubeSign_def, Finset.smul_sum]
  calc
    ∑ v : Fin n → Bool, (-1 : ℤ) ^ weight v • f (θ v)
        = ∑ v : Fin n → Bool, (-1 : ℤ) ^ θ.reflectionCount •
            ((-1 : ℤ) ^ weight (θ v) • f (θ v)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← mul_smul, θ.negOnePow_weight v, ← mul_assoc, ← pow_add,
            show θ.reflectionCount + θ.reflectionCount = 2 * θ.reflectionCount by omega,
            pow_mul, neg_one_sq, one_pow, one_mul]
    _ = ∑ u : Fin n → Bool, (-1 : ℤ) ^ θ.reflectionCount • ((-1 : ℤ) ^ weight u • f u) :=
          Fintype.sum_equiv θ.toEquiv _ _ fun _ ↦ rfl

/-- The `j`-th term `g(γ_n⁻¹(j))^{(-1)^j}` in the Gray-order expansion of `σ_n(g)`. -/
@[expose] noncomputable def grayTerm {G : Type*} [Group G] {n : ℕ} (g : (Fin n → Bool) → G)
    (j : ℕ) : G :=
  if h : j < 2 ^ n then
    let v := (grayEquiv n).symm ⟨j, h⟩
    if j % 2 = 0 then g v else (g v)⁻¹
  else 1

/-- Explicit Gray-order product formula:
`σ_n(g) = ∏_{j = 2^n - 1 down to 0} g(γ_n⁻¹(j))^{(-1)^j}`. -/
theorem cubeSign_eq_gray_prod {G : Type*} [Group G] {n : ℕ} (g : (Fin n → Bool) → G) :
    cubeSign g = ((List.range (2 ^ n)).reverse.map (grayTerm g)).prod := by
  induction n with
  | zero =>
    have h0 : grayOrder (zero 0) = 0 := by simp
    have hsymm : (grayEquiv 0).symm ⟨0, by simp⟩ = zero 0 :=
      (grayEquiv 0).symm_apply_eq.mpr (Fin.ext h0)
    rw [cubeSign_zero, pow_zero, List.range_one, List.reverse_singleton, List.map_singleton,
      List.prod_singleton]
    dsimp only [grayTerm]
    split_ifs <;> try omega
    exact congrArg g hsymm.symm
  | succ n ih =>
    have hr : List.range (2 ^ (n + 1)) =
        List.range (2 ^ n) ++ (List.range (2 ^ n)).map (2 ^ n + ·) := by
      rw [pow_succ', two_mul, List.range_add]
    rw [cubeSign_succ, ih (slice g true), ih (slice g false), hr, List.reverse_append,
      List.map_append, List.prod_append]
    congr 1
    · rw [List.map_reverse, List.prod_inv_reverse]
      have hrev : (List.map (fun x ↦ x⁻¹)
          (List.map (grayTerm (slice g true)) (List.range (2 ^ n))).reverse).reverse =
          List.map (fun x ↦ (grayTerm (slice g true) x)⁻¹) (List.range (2 ^ n)) := by
        rw [List.map_reverse, List.reverse_reverse, List.map_map]
        rfl
      rw [hrev, List.map_reverse, List.map_map]
      have hlen : (List.map (fun x ↦ (grayTerm (slice g true) x)⁻¹) (List.range (2 ^ n))).length =
          (List.map (grayTerm g ∘ (2 ^ n + ·)) (List.range (2 ^ n))).reverse.length := by simp
      refine congrArg List.prod (List.ext_get hlen fun k hk1 _ ↦ ?_)
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_reverse,
        List.getElem_range, List.length_map, List.length_range, Function.comp_apply]
      have _hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ', two_mul]
      have hsum_k : 2 ^ n + (2 ^ n - 1 - k) < 2 ^ (n + 1) := by omega
      have hval_snoc : grayOrder (Fin.snoc ((grayEquiv n).symm ⟨k, hk1⟩) true) =
          2 ^ n + (2 ^ n - 1 - k) := by
        rw [grayOrder_snoc_true]
        have heq := congrArg Fin.val ((grayEquiv n).apply_symm_apply ⟨k, hk1⟩)
        simp only [coe_grayEquiv_apply] at heq
        omega
      have hsymm_eq : (grayEquiv (n + 1)).symm ⟨2 ^ n + (2 ^ n - 1 - k), hsum_k⟩ =
          Fin.snoc ((grayEquiv n).symm ⟨k, hk1⟩) true := by
        apply (grayEquiv (n + 1)).symm_apply_eq.mpr
        ext
        simpa [coe_grayEquiv_apply] using hval_snoc.symm
      have hmod : (2 ^ n + (2 ^ n - 1 - k)) % 2 = 1 - k % 2 := by
        have _h2 : 2 ^ n ≥ 1 := Nat.one_le_pow n 2 (by omega)
        omega
      dsimp only [grayTerm]
      split_ifs <;> try omega
      all_goals simp [hsymm_eq, slice_apply]
    · refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
      have hjlt : j < 2 ^ n := List.mem_range.mp (List.mem_reverse.mp hj)
      have hjlt' : j < 2 ^ (n + 1) :=
        lt_of_lt_of_le hjlt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
      have hsymm_eq : (grayEquiv (n + 1)).symm ⟨j, hjlt'⟩ =
          Fin.snoc ((grayEquiv n).symm ⟨j, hjlt⟩) false := by
        apply (grayEquiv (n + 1)).symm_apply_eq.mpr
        ext
        rw [coe_grayEquiv_apply, grayOrder_snoc_false]
        exact (congrArg Fin.val ((grayEquiv n).apply_symm_apply ⟨j, hjlt⟩)).symm
      dsimp only [grayTerm]
      split_ifs <;> try omega
      all_goals simp [hsymm_eq, slice_apply]

end ConcatAndSign

end PaperLib.DiscreteCube
