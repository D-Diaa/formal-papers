module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeTangent

import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Nakayama

/-!
# Local Regular Sequences at Nodes of Rational Combs

Constructs regular-sequence local defining equations `(g, a, b)` and `(g, a * b)` at every node
`(i, m)` of a `RationalComb k r s` (`r ≥ 2`) in the local ring
`Localization.AtPrime (mvMaxIdeal p)` on any chart `{X_{row0} ≠ 0}` containing the node, together
with ideal-splitting API lemmas for `nodeTuple` and `nodeSeq`.

## Main declarations

* `AlgebraicGeometry.forall_nodeTuple`, `AlgebraicGeometry.forall_nodeSeq`: componentwise
  predicate lifting across `nodeTuple` and `nodeSeq`.
* `AlgebraicGeometry.span_range_comp_nodeSeq`, `AlgebraicGeometry.span_range_comp_nodeTuple`:
  ideal-span decompositions for mapped `nodeSeq` and `nodeTuple` families.
* `AlgebraicGeometry.exists_node_atPrime_regSeq`: exact regular-sequence presentations of
  `compIdeal 0`, `compIdeal i.succ`, their intersection, and `mvMaxIdeal p` in
  `Localization.AtPrime (mvMaxIdeal p)`, with invertible `r × r` Jacobian.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section NodeLocalRegSeq

open PaperLib.AlgebraicGeometry PaperLib.RingTheory

variable {k : Type*} [Field k] {r s : ℕ}

private theorem isRegSeq_finCongr {A : Type*} [CommRing A] {m n : ℕ} (hmn : m = n)
    {h : Fin m → A} (hh : IsRegSeq h) :
    IsRegSeq (fun i : Fin n ↦ h (Fin.cast hmn.symm i)) := by subst hmn; simpa using hh

private theorem range_nodeTuple (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (a b : α) :
    Set.range (nodeTuple hr g a b) =
      Set.range (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g a) b) := by
  ext x; simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast (by omega) i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.cast (by omega) j, ?_⟩⟩
  change Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g a) b _ = x; simpa using hj

private theorem range_nodeSeq (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (c : α) :
    Set.range (nodeSeq hr g c) = Set.range (Fin.snoc (α := fun _ ↦ α) g c) := by
  ext x; simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast (by omega) i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.cast (by omega) j, ?_⟩⟩
  change Fin.snoc (α := fun _ ↦ α) g c _ = x; simpa using hj

/-- A predicate `Q` holds on every entry of `nodeTuple hr g a b` whenever it holds on `g`, `a`,
and `b`. -/
theorem forall_nodeTuple (hr : 2 ≤ r) {α : Type*} {Q : α → Prop}
    {g : Fin (r - 2) → α} {a b : α} (hg : ∀ j, Q (g j)) (ha : Q a) (hb : Q b) :
    ∀ idx : Fin r, Q (nodeTuple hr g a b idx) := by
  intro idx; let hrr : r = (r - 2) + 1 + 1 := by omega
  change Q (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g a) b (Fin.cast hrr idx))
  generalize Fin.cast hrr idx = j
  exact Fin.lastCases (by simpa using hb)
    (fun j' ↦ Fin.lastCases (by simpa using ha) (fun j'' ↦ by simpa using hg j'') j') j

/-- A predicate `Q` holds on every entry of `nodeSeq hr g c` whenever it holds on `g` and `c`. -/
theorem forall_nodeSeq (hr : 2 ≤ r) {α : Type*} {Q : α → Prop}
    {g : Fin (r - 2) → α} {c : α} (hg : ∀ j, Q (g j)) (hc : Q c) :
    ∀ idx : Fin (r - 1), Q (nodeSeq hr g c idx) := by
  intro idx
  let hrr : r - 1 = (r - 2) + 1 := by omega
  change Q (Fin.snoc (α := fun _ ↦ α) g c (Fin.cast hrr idx))
  generalize Fin.cast hrr idx = j
  exact Fin.lastCases (by simpa using hc) (fun j' ↦ by simpa using hg j') j

private theorem det_nodeTuple_swap_ne_zero (hr : 2 ≤ r) {α : Type*} (φ : α → Fin r → k)
    {g1 g2 : Fin (r - 2) → α} {a b : α} (hg : ∀ j, φ (g2 j) = φ (g1 j))
    (hdet : (Matrix.of fun idx col : Fin r ↦ φ (nodeTuple hr g1 a b idx) col).det ≠ 0) :
    (Matrix.of fun idx col : Fin r ↦ φ (nodeTuple hr g2 b a idx) col).det ≠ 0 := by
  let hrr : r = (r - 2) + 1 + 1 := by omega
  let M0 : Matrix (Fin r) (Fin r) k := Matrix.of fun idx col ↦ φ (nodeTuple hr g1 a b idx) col
  let M1 : Matrix (Fin r) (Fin r) k := Matrix.of fun idx col ↦ φ (nodeTuple hr g2 b a idx) col
  let iA : Fin r := Fin.cast hrr.symm (Fin.last (r - 2)).castSucc
  let iB : Fin r := Fin.cast hrr.symm (Fin.last (r - 2 + 1))
  let σ : Equiv.Perm (Fin r) := Equiv.swap iA iB
  have hM1 : M1 = M0.submatrix σ id := by
    ext idx col
    simp only [M1, M0, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    have hidx : idx = Fin.cast hrr.symm (Fin.cast hrr idx) := by simp
    rw [hidx]
    generalize Fin.cast hrr idx = j
    let t1 := Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g1 a) b
    let t2 := Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g2 b) a
    refine Fin.lastCases ?_ (fun j' ↦ Fin.lastCases ?_ (fun j'' ↦ ?_) j') j
    · change φ (t2 (Fin.last (r - 2 + 1))) col = φ (t1 (Fin.cast hrr (σ iB))) col
      rw [show Fin.cast hrr (σ iB) = (Fin.last (r - 2)).castSucc by
        simp [σ, Equiv.swap_apply_right, iA]]
      simp [t1, t2]
    · change φ (t2 (Fin.last (r - 2)).castSucc) col = φ (t1 (Fin.cast hrr (σ iA))) col
      rw [show Fin.cast hrr (σ iA) = Fin.last (r - 2 + 1) by simp [σ, Equiv.swap_apply_left, iB]]
      simp [t1, t2]
    · have hne1 : Fin.cast hrr.symm j''.castSucc.castSucc ≠ iA := fun h ↦ by
        have := congrArg Fin.val h; dsimp [iA] at this; omega
      have hne2 : Fin.cast hrr.symm j''.castSucc.castSucc ≠ iB := fun h ↦ by
        have := congrArg Fin.val h; dsimp [iB] at this; omega
      change φ (t2 j''.castSucc.castSucc) col =
        φ (t1 (Fin.cast hrr (σ (Fin.cast hrr.symm j''.castSucc.castSucc)))) col
      rw [show Fin.cast hrr (σ (Fin.cast hrr.symm j''.castSucc.castSucc)) = j''.castSucc.castSucc
        by simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]]
      simp [t1, t2, hg j'']
  change M1.det ≠ 0
  rw [hM1, Matrix.det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h]; simpa only [Units.val_one, Int.cast_one, one_mul] using hdet
  · rw [h]; simpa only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_ne_zero] using hdet

private theorem span_snoc {A : Type*} [CommRing A] {m : ℕ} (g : Fin m → A) (c : A) :
    Ideal.span (Set.range (Fin.snoc (α := fun _ ↦ A) g c)) =
      Ideal.span (Set.range g) ⊔ Ideal.span {c} := by
  rw [← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.lastCases (Or.inr (by simp)) (fun i ↦ Or.inl ⟨i, by simp⟩) j
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨i.castSucc, by simp⟩
    · exact ⟨Fin.last m, by simp⟩

private theorem map_range_nodeTuple {A B : Type*} (φ : A → B) (hr : 2 ≤ r)
    (g : Fin (r - 2) → A) (a b : A) :
    Set.range (φ ∘ nodeTuple hr g a b) =
      Set.range (Fin.snoc (α := fun _ ↦ B) (Fin.snoc (α := fun _ ↦ B) (φ ∘ g) (φ a)) (φ b)) := by
  rw [Set.range_comp, range_nodeTuple, ← Set.range_comp]
  congr 1; funext j
  refine Fin.lastCases (by simp) (fun j' ↦ Fin.lastCases (by simp) (fun j'' ↦ by simp) j') j

private theorem map_range_nodeSeq {A B : Type*} (φ : A → B) (hr : 2 ≤ r)
    (g : Fin (r - 2) → A) (c : A) :
    Set.range (φ ∘ nodeSeq hr g c) = Set.range (Fin.snoc (α := fun _ ↦ B) (φ ∘ g) (φ c)) := by
  rw [Set.range_comp, range_nodeSeq, ← Set.range_comp]
  congr 1; funext j
  refine Fin.lastCases (by simp) (fun j' ↦ by simp) j

/-- The ideal spanned by `φ ∘ nodeSeq hr g c` splits as the join of the ideal spanned by `φ ∘ g`
and the principal ideal `(φ c)`. -/
theorem span_range_comp_nodeSeq {A B : Type*} [CommRing B] (φ : A → B) (hr : 2 ≤ r)
    (g : Fin (r - 2) → A) (c : A) :
    Ideal.span (Set.range (φ ∘ nodeSeq hr g c)) =
      Ideal.span (Set.range (φ ∘ g)) ⊔ Ideal.span {φ c} := by
  rw [map_range_nodeSeq, span_snoc]

/-- The ideal spanned by `φ ∘ nodeTuple hr g a b` splits as the join of the ideal spanned by
`φ ∘ g` and the principal ideals `(φ a)` and `(φ b)`. -/
theorem span_range_comp_nodeTuple {A B : Type*} [CommRing B] (φ : A → B) (hr : 2 ≤ r)
    (g : Fin (r - 2) → A) (a b : A) :
    Ideal.span (Set.range (φ ∘ nodeTuple hr g a b)) =
      Ideal.span (Set.range (φ ∘ g)) ⊔ Ideal.span {φ a} ⊔ Ideal.span {φ b} := by
  rw [map_range_nodeTuple, span_snoc, span_snoc]

/-- At any node `(i, m)` in chart `row0` (`compPoly C 0 row0 ≠ 0`, `compPoly C i.succ row0 ≠ 0`),
produces polynomials `g : Fin (r - 2) → P`, `a, b : P` giving exact regular-sequence presentations
of `compIdeal 0`, `compIdeal i.succ`, their intersection, and `mvMaxIdeal p` in
`Localization.AtPrime (mvMaxIdeal p)`, with invertible `r × r` Jacobian. -/
theorem exists_node_atPrime_regSeq (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (i : Fin s) (m : Fin (r + 2))
    (hrow0 : compPoly C 0 row0 ≠ 0) (hrow1 : compPoly C i.succ row0 ≠ 0)
    (hw0 : (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) row0 ≠ 0) :
    let p := compPt C 0 row0 1 (C.spinePt i m)
    let I₀ := RingHom.ker (evChartComp C 0 row0).toRingHom
    let I₁ := RingHom.ker (evChartComp C i.succ row0).toRingHom
    let R := Localization.AtPrime (mvMaxIdeal p)
    let ι := algebraMap (MvPolynomial (Fin r) k) R
    ∃ (g : Fin (r - 2) → MvPolynomial (Fin r) k) (a b : MvPolynomial (Fin r) k),
      (∀ j, g j ∈ I₀ ⊓ I₁) ∧
      a ∈ I₀ ∧
      b ∈ I₁ ∧
      (Matrix.of fun idx col : Fin r ↦ diffAt p (nodeTuple hr g a b idx) col).det ≠ 0 ∧
      IsRegSeq (ι ∘ nodeTuple hr g a b) ∧
      IsRegSeq (ι ∘ nodeTuple hr g b a) ∧
      IsRegSeq (ι ∘ nodeSeq hr g (a * b)) ∧
      Ideal.map ι I₀ = Ideal.span (Set.range (ι ∘ nodeSeq hr g a)) ∧
      Ideal.map ι I₁ = Ideal.span (Set.range (ι ∘ nodeSeq hr g b)) ∧
      Ideal.map ι (I₀ ⊓ I₁) = Ideal.span (Set.range (ι ∘ nodeSeq hr g (a * b))) ∧
      Ideal.map ι (mvMaxIdeal p) = Ideal.span (Set.range (ι ∘ nodeTuple hr g a b)) := by
  classical
  let p := compPt C 0 row0 1 (C.spinePt i m)
  let I₀ := RingHom.ker (evChartComp C 0 row0).toRingHom
  let I₁ := RingHom.ker (evChartComp C i.succ row0).toRingHom
  let R := Localization.AtPrime (mvMaxIdeal p)
  let ι := algebraMap (MvPolynomial (Fin r) k) R
  let _ : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing (mvMaxIdeal p).primeCompl R inferInstance
  have hI₀_eq : minorIdeal (C.comp 0) row0 = I₀ := minorIdeal_eq_compIdeal hr C 0 row0 hrow0
  have hI₁_eq : minorIdeal (C.comp i.succ) row0 = I₁ :=
    minorIdeal_eq_compIdeal hr C i.succ row0 hrow1
  obtain ⟨hγ, hw₁_eq⟩ := nodeRatio_spec C i m
  have hw₁ : (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) row0 ≠ 0 := by
    rw [hw₁_eq, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hγ hw0
  have hp_eq : p = compPt C i.succ row0 1 (C.toothPt i m) := by
    ext j
    change affineVeronesePt (C.comp 0) row0 1 (C.spinePt i m) j =
      affineVeronesePt (C.comp i.succ) row0 1 (C.toothPt i m) j
    simp only [affineVeronesePt_apply, hw₁_eq, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hγ]
  have hI₀_le : I₀ ≤ mvMaxIdeal p := by
    rw [← hI₀_eq]
    change Ideal.span _ ≤ mvMaxIdeal p
    rw [Ideal.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [SetLike.mem_coe, mem_mvMaxIdeal_iff]
    exact eval_minor2x2_affineVeronesePt (C.comp_det_ne_zero 0) row0 1 (C.spinePt i m) hw0 x y
  have hI₁_le : I₁ ≤ mvMaxIdeal p := by
    rw [← hI₁_eq]
    change Ideal.span _ ≤ mvMaxIdeal p
    rw [Ideal.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [SetLike.mem_coe, mem_mvMaxIdeal_iff, hp_eq]
    exact eval_minor2x2_affineVeronesePt (C.comp_det_ne_zero i.succ) row0 1
      (C.toothPt i m) hw₁ x y
  have hI₀_prime : I₀.IsPrime := RingHom.ker_isPrime _
  have hI₁_prime : I₁.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f0, f1, a, b, hf0_m, ha_m, hf1_m, hb_m, hdiff_eq, ha_t1, hb_t0, hdet_f⟩ :=
    exists_node_basis_polys hr C row0 i m hw0
  have hf0_I0 : ∀ j, f0 j ∈ I₀ := fun j ↦ hI₀_eq ▸ hf0_m j
  have ha_I0 : a ∈ I₀ := hI₀_eq ▸ ha_m
  have hf1_I1 : ∀ j, f1 j ∈ I₁ := fun j ↦ hI₁_eq ▸ hf1_m j
  have hb_I1 : b ∈ I₁ := hI₁_eq ▸ hb_m
  have hmR : IsLocalRing.maximalIdeal R = Ideal.map ι (mvMaxIdeal p) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal (p := mvMaxIdeal p) (Rₚ := R)).symm
  -- Step 1: `mR = I₀_R ⊔ (b)_R = I₁_R ⊔ (a)_R`, so `mR^2 ≤ (I₀ * m_p)_R ⊔ (I₁ * m_p)_R`.
  have hmax0 : Ideal.map ι (mvMaxIdeal p) = Ideal.map ι I₀ ⊔ Ideal.span {ι b} := by
    have hsp : Ideal.span (Set.range (ι ∘ nodeTuple hr f0 a b)) =
        IsLocalRing.maximalIdeal R :=
      span_eq_maximalIdeal_of_jacobian_isUnit p (nodeTuple hr f0 a b)
        (fun idx ↦ (mem_mvMaxIdeal_iff p _).mp
          (forall_nodeTuple hr (fun j ↦ hI₀_le (hf0_I0 j)) (hI₀_le ha_I0) (hI₁_le hb_I1) idx))
        hdet_f
    rw [← hmR]
    apply le_antisymm
    · rw [← hsp, Ideal.span_le]
      rintro _ ⟨idx, rfl⟩
      exact forall_nodeTuple hr
        (Q := fun q ↦ ι q ∈ Ideal.map ι I₀ ⊔ Ideal.span {ι b})
        (fun j ↦ Submodule.mem_sup_left (Ideal.mem_map_of_mem ι (hf0_I0 j)))
        (Submodule.mem_sup_left (Ideal.mem_map_of_mem ι ha_I0))
        (Submodule.mem_sup_right (Ideal.subset_span rfl)) idx
    · exact sup_le ((Ideal.map_mono hI₀_le).trans hmR.ge)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (hmR.symm ▸ Ideal.mem_map_of_mem ι (hI₁_le hb_I1))))
  have hdet_f1 : (Matrix.of fun idx col : Fin r ↦
      diffAt p (nodeTuple hr f1 b a idx) col).det ≠ 0 :=
    det_nodeTuple_swap_ne_zero hr (diffAt p) (fun j ↦ (hdiff_eq j).symm) hdet_f
  have hmax1 : Ideal.map ι (mvMaxIdeal p) = Ideal.map ι I₁ ⊔ Ideal.span {ι a} := by
    have hsp : Ideal.span (Set.range (ι ∘ nodeTuple hr f1 b a)) =
        IsLocalRing.maximalIdeal R :=
      span_eq_maximalIdeal_of_jacobian_isUnit p (nodeTuple hr f1 b a)
        (fun idx ↦ (mem_mvMaxIdeal_iff p _).mp
          (forall_nodeTuple hr (fun j ↦ hI₁_le (hf1_I1 j)) (hI₁_le hb_I1) (hI₀_le ha_I0) idx))
        hdet_f1
    rw [← hmR]
    apply le_antisymm
    · rw [← hsp, Ideal.span_le]
      rintro _ ⟨idx, rfl⟩
      exact forall_nodeTuple hr
        (Q := fun q ↦ ι q ∈ Ideal.map ι I₁ ⊔ Ideal.span {ι a})
        (fun j ↦ Submodule.mem_sup_left (Ideal.mem_map_of_mem ι (hf1_I1 j)))
        (Submodule.mem_sup_left (Ideal.mem_map_of_mem ι hb_I1))
        (Submodule.mem_sup_right (Ideal.subset_span rfl)) idx
    · exact sup_le ((Ideal.map_mono hI₁_le).trans hmR.ge)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (hmR.symm ▸ Ideal.mem_map_of_mem ι (hI₀_le ha_I0))))
  have hsq_le : Ideal.map ι (mvMaxIdeal p ^ 2) ≤
      Ideal.map ι (I₀ * mvMaxIdeal p ⊔ I₁ * mvMaxIdeal p) := by
    rw [Ideal.map_pow, sq, Ideal.map_sup, Ideal.map_mul, Ideal.map_mul]
    refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    rw [hmax0, Submodule.mem_sup] at hx
    obtain ⟨x₀, hx₀, xb, hxb, rfl⟩ := hx
    rw [Ideal.mem_span_singleton] at hxb
    obtain ⟨r₀, rfl⟩ := hxb
    rw [hmax1, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, ya, hya, rfl⟩ := hy
    rw [Ideal.mem_span_singleton] at hya
    obtain ⟨r₁, rfl⟩ := hya
    have hy_mem : y₁ + ι a * r₁ ∈ Ideal.map ι (mvMaxIdeal p) :=
      hmax1.symm ▸ Submodule.add_mem _ (Submodule.mem_sup_left hy₁)
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r₁, rfl⟩))
    have hb_mem : ι b * r₀ ∈ Ideal.map ι (mvMaxIdeal p) :=
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem ι (hI₁_le hb_I1))
    have hsplit : (x₀ + ι b * r₀) * (y₁ + ι a * r₁) =
        (x₀ * (y₁ + ι a * r₁) + ι a * (r₁ * (ι b * r₀))) + (y₁ * (ι b * r₀)) := by ring
    rw [hsplit]
    refine Ideal.add_mem _ (Submodule.mem_sup_left (Ideal.add_mem _ (Ideal.mul_mem_mul hx₀ hy_mem)
      (Ideal.mul_mem_mul (Ideal.mem_map_of_mem ι ha_I0) (Ideal.mul_mem_left _ _ hb_mem))))
      (Submodule.mem_sup_right (Ideal.mul_mem_mul hy₁ hb_mem))
  -- Step 2: Lift `f0 j, f1 j` to `g j ∈ I₀ ⊓ I₁` matching `diffAt p (f0 j)` up to a unit.
  have hg_ex : ∀ j : Fin (r - 2), ∃ (g : MvPolynomial (Fin r) k) (u : MvPolynomial (Fin r) k),
      MvPolynomial.eval p u ≠ 0 ∧ g ∈ I₀ ⊓ I₁ ∧
        diffAt p g = MvPolynomial.eval p u • diffAt p (f0 j) := by
    intro j
    have hsub_sq : f0 j - f1 j ∈ mvMaxIdeal p ^ 2 := by
      have ht := taylor_sub_mem_pointVanishingIdeal_sq p (f0 j - f1 j)
      have h0 : MvPolynomial.eval p (f0 j - f1 j) = 0 := by
        rw [map_sub, (mem_mvMaxIdeal_iff p _).mp (hI₀_le (hf0_I0 j)),
          (mem_mvMaxIdeal_iff p _).mp (hI₁_le (hf1_I1 j)), sub_self]
      have hd : diffAt p (f0 j - f1 j) = 0 := by rw [diffAt_sub, hdiff_eq j, sub_self]
      simp only [h0, map_zero, sub_zero, hd, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero] at ht
      exact ht
    have hmem := hsq_le (Ideal.mem_map_of_mem ι hsub_sq)
    rw [IsLocalization.mem_map_algebraMap_iff (mvMaxIdeal p).primeCompl] at hmem
    obtain ⟨⟨⟨w, hw⟩, ⟨u₁, hu₁⟩⟩, hwu⟩ := hmem
    dsimp only at hwu
    have hwu' : ι ((f0 j - f1 j) * u₁) = ι w := by rw [map_mul]; exact hwu
    rw [IsLocalization.eq_iff_exists (mvMaxIdeal p).primeCompl] at hwu'
    obtain ⟨⟨u₂, hu₂⟩, hu2⟩ := hwu'
    dsimp only at hu2
    let u := u₂ * u₁
    have hu_nmem : u ∉ mvMaxIdeal p := (mvMaxIdeal p).primeCompl.mul_mem hu₂ hu₁
    have hu_ne : MvPolynomial.eval p u ≠ 0 := by
      intro h0; exact hu_nmem ((mem_mvMaxIdeal_iff p u).mpr h0)
    have hprod : u * (f0 j - f1 j) ∈ I₀ * mvMaxIdeal p ⊔ I₁ * mvMaxIdeal p := by
      have : u * (f0 j - f1 j) = u₂ * w := by
        calc u * (f0 j - f1 j) = u₂ * ((f0 j - f1 j) * u₁) := by dsimp [u]; ring
          _ = u₂ * w := hu2
      rw [this]
      exact Ideal.mul_mem_left _ _ hw
    rw [Submodule.mem_sup] at hprod
    obtain ⟨d₀, hd₀, d₁, hd₁, hd_eq⟩ := hprod
    let g := u * f0 j - d₀
    have hg_eq1 : g = u * f1 j + d₁ := by
      dsimp only [g]
      have : u * f0 j - u * f1 j = d₀ + d₁ := by rw [← mul_sub]; exact hd_eq.symm
      linear_combination this
    have hd₀_I0 : d₀ ∈ I₀ := Ideal.mul_le_left hd₀
    have hd₁_I1 : d₁ ∈ I₁ := Ideal.mul_le_left hd₁
    have hd₀_sq : d₀ ∈ mvMaxIdeal p ^ 2 := by
      rw [sq]
      exact Ideal.mul_mono hI₀_le le_rfl hd₀
    refine ⟨g, u, hu_ne, ⟨Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hf0_I0 j)) hd₀_I0,
      by rw [hg_eq1]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hf1_I1 j)) hd₁_I1⟩, ?_⟩
    rw [show g = u * f0 j - d₀ from rfl, diffAt_sub, diffAt_mul,
      diffAt_eq_zero_of_mem_pointVanishingIdeal_sq p hd₀_sq, sub_zero,
      (mem_mvMaxIdeal_iff p _).mp (hI₀_le (hf0_I0 j)), zero_smul, add_zero]
  choose g u hu_ne hg_mem hg_diff using hg_ex
  -- Step 3: Determinant of `Jac(g, a, b)` is nonzero (`∏ u(p) * det(Jac(f0, a, b))`).
  have hdet_g : (Matrix.of fun idx col : Fin r ↦
      diffAt p (nodeTuple hr g a b idx) col).det ≠ 0 := by
    let hrr : r = (r - 2) + 1 + 1 := by omega
    let sc : Fin r → k := nodeTuple hr (fun j ↦ MvPolynomial.eval p (u j)) 1 1
    let Mf : Matrix (Fin r) (Fin r) k := Matrix.of fun idx col ↦
      diffAt p (nodeTuple hr f0 a b idx) col
    let Mg : Matrix (Fin r) (Fin r) k := Matrix.of fun idx col ↦
      diffAt p (nodeTuple hr g a b idx) col
    have hMg : Mg = Matrix.diagonal sc * Mf := by
      ext idx col
      simp only [Mg, Mf, Matrix.diagonal_mul, Matrix.of_apply, sc]
      change diffAt p (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k)
          (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) g a) b (Fin.cast hrr idx)) col =
        Fin.snoc (α := fun _ ↦ k) (Fin.snoc (α := fun _ ↦ k)
            (fun j ↦ MvPolynomial.eval p (u j)) 1) 1 (Fin.cast hrr idx) *
          diffAt p (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k)
            (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) f0 a) b (Fin.cast hrr idx)) col
      generalize Fin.cast hrr idx = j
      refine Fin.lastCases (by simp) (fun j' ↦ Fin.lastCases (by simp) (fun j'' ↦ by
        simp only [Fin.snoc_castSucc]; exact congrFun (hg_diff j'') col) j') j
    rw [show (Matrix.of fun idx col : Fin r ↦ diffAt p (nodeTuple hr g a b idx) col) = Mg from rfl,
      hMg, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_) hdet_f
    exact forall_nodeTuple hr (Q := fun c : k ↦ c ≠ 0) hu_ne one_ne_zero one_ne_zero idx
  have hdet_g_swap : (Matrix.of fun idx col : Fin r ↦
      diffAt p (nodeTuple hr g b a idx) col).det ≠ 0 :=
    det_nodeTuple_swap_ne_zero hr (diffAt p) (fun _ ↦ rfl) hdet_g
  -- Step 4: Regular sequences and maximal ideal generation.
  have hg_ev0 : ∀ idx, MvPolynomial.eval p (nodeTuple hr g a b idx) = 0 := fun idx ↦
    (mem_mvMaxIdeal_iff p _).mp
      (forall_nodeTuple hr (fun j ↦ hI₀_le (hg_mem j).1) (hI₀_le ha_I0) (hI₁_le hb_I1) idx)
  have hgs_ev0 : ∀ idx, MvPolynomial.eval p (nodeTuple hr g b a idx) = 0 := fun idx ↦
    (mem_mvMaxIdeal_iff p _).mp
      (forall_nodeTuple hr (fun j ↦ hI₀_le (hg_mem j).1) (hI₁_le hb_I1) (hI₀_le ha_I0) idx)
  have hreg_ab : IsRegSeq (ι ∘ nodeTuple hr g a b) :=
    isRegSeq_atPrime_of_jacobian_isUnit p (nodeTuple hr g a b) hg_ev0 hdet_g
  have hreg_ba : IsRegSeq (ι ∘ nodeTuple hr g b a) :=
    isRegSeq_atPrime_of_jacobian_isUnit p (nodeTuple hr g b a) hgs_ev0 hdet_g_swap
  have hreg_a : IsRegSeq (Fin.snoc (α := fun _ ↦ R) (ι ∘ g) (ι a)) := by
    let hrr : r = (r - 2) + 1 + 1 := by omega
    have h1 := isRegSeq_finCongr hrr hreg_ab
    have h2 := h1.take (Nat.le_succ (r - 2 + 1))
    convert h2 using 1
    funext j
    change Fin.snoc (α := fun _ ↦ R) (ι ∘ g) (ι a) j =
      ι (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) g a) b
        (Fin.cast hrr (Fin.cast hrr.symm j.castSucc)))
    rw [Fin.cast_cast, Fin.cast_refl, id_eq, Fin.snoc_castSucc]
    refine Fin.lastCases (by simp) (fun j' ↦ by simp) j
  have hreg_b : IsRegSeq (Fin.snoc (α := fun _ ↦ R) (ι ∘ g) (ι b)) := by
    let hrr : r = (r - 2) + 1 + 1 := by omega
    have h1 := isRegSeq_finCongr hrr hreg_ba
    have h2 := h1.take (Nat.le_succ (r - 2 + 1))
    convert h2 using 1
    funext j
    change Fin.snoc (α := fun _ ↦ R) (ι ∘ g) (ι b) j =
      ι (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k)
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) g b) a
        (Fin.cast hrr (Fin.cast hrr.symm j.castSucc)))
    rw [Fin.cast_cast, Fin.cast_refl, id_eq, Fin.snoc_castSucc]
    refine Fin.lastCases (by simp) (fun j' ↦ by simp) j
  have hreg_mul : IsRegSeq (ι ∘ nodeSeq hr g (a * b)) := by
    let hrr : r - 2 + 1 = r - 1 := by omega
    have hmul : IsRegSeq (Fin.snoc (α := fun _ ↦ R) (ι ∘ g) (ι a * ι b)) :=
      isRegSeq_of_mul_last hreg_a hreg_b
    have hmul' := isRegSeq_finCongr hrr hmul
    convert hmul' using 1
    funext idx
    change ι (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) g (a * b) (Fin.cast hrr.symm idx)) =
      Fin.snoc (α := fun _ ↦ R) (ι ∘ g) (ι a * ι b) (Fin.cast hrr.symm idx)
    generalize Fin.cast hrr.symm idx = j
    refine Fin.lastCases (by simp [map_mul]) (fun j' ↦ by simp) j
  have hmax_g : Ideal.map ι (mvMaxIdeal p) = Ideal.span (Set.range (ι ∘ nodeTuple hr g a b)) := by
    rw [← hmR]
    exact (span_eq_maximalIdeal_of_jacobian_isUnit p (nodeTuple hr g a b) hg_ev0 hdet_g).symm
  -- Step 5: Nakayama identifies `I₀_R = (g, a)`, `I₁_R = (g, b)`, and `(I₀ ⊓ I₁)_R = (g, a * b)`.
  have hI₀R_prime : (Ideal.map ι I₀).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (mvMaxIdeal p).primeCompl R I₀ hI₀_prime
      (Set.disjoint_left.mpr fun x hxP hxI ↦ hxP (hI₀_le hxI))
  have hI₁R_prime : (Ideal.map ι I₁).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (mvMaxIdeal p).primeCompl R I₁ hI₁_prime
      (Set.disjoint_left.mpr fun x hxP hxI ↦ hxP (hI₁_le hxI))
  have hcomap_prime : ∀ {I : Ideal (MvPolynomial (Fin r) k)} (_ : I.IsPrime) (_ : I ≤ mvMaxIdeal p)
      {q : MvPolynomial (Fin r) k}, ι q ∈ Ideal.map ι I → q ∈ I := fun {I} hIp hIle {q} hq ↦ by
    rw [IsLocalization.mem_map_algebraMap_iff (mvMaxIdeal p).primeCompl] at hq
    obtain ⟨⟨⟨w, hw⟩, ⟨u₁, hu₁⟩⟩, hwu⟩ := hq
    dsimp only at hwu
    have hwu' : ι (q * u₁) = ι w := by rw [map_mul]; exact hwu
    rw [IsLocalization.eq_iff_exists (mvMaxIdeal p).primeCompl] at hwu'
    obtain ⟨⟨u₂, hu₂⟩, hu2⟩ := hwu'
    have hmem : (u₂ * u₁) * q ∈ I := by
      have : (u₂ * u₁) * q = u₂ * w := by
        calc (u₂ * u₁) * q = u₂ * (q * u₁) := by ring
          _ = u₂ * w := hu2
      rw [this]; exact Ideal.mul_mem_left I u₂ hw
    exact (hIp.mem_or_mem hmem).resolve_left
      (fun h ↦ (mvMaxIdeal p).primeCompl.mul_mem hu₂ hu₁ (hIle h))
  have hb_nmem0 : ι b ∉ Ideal.map ι I₀ := by
    intro hb0
    have hbP : b ∈ I₀ := hcomap_prime hI₀_prime hI₀_le hb0
    have h0 := diffAt_dot_affineVeroneseTan_eq_zero (C.comp_det_ne_zero 0) row0
      (C.spinePt i m) hw0 (hI₀_eq.symm ▸ hbP)
    exact zero_ne_one (h0.symm.trans hb_t0)
  have ha_nmem1 : ι a ∉ Ideal.map ι I₁ := by
    intro ha1
    have haP : a ∈ I₁ := hcomap_prime hI₁_prime hI₁_le ha1
    have h0 := diffAt_dot_affineVeroneseTan_eq_zero (C.comp_det_ne_zero i.succ) row0
      (C.toothPt i m) hw₁ (hI₁_eq.symm ▸ haP)
    change diffAt (compPt C i.succ row0 1 (C.toothPt i m)) a ⬝ᵥ _ = 0 at h0
    rw [← hp_eq] at h0
    exact zero_ne_one (h0.symm.trans ha_t1)
  have hspan_I₀ : Ideal.map ι I₀ = Ideal.span (Set.range (ι ∘ nodeSeq hr g a)) := by
    let J₀ := Ideal.span (Set.range (ι ∘ nodeSeq hr g a))
    have hJ₀_le : J₀ ≤ Ideal.map ι I₀ := by
      rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
      exact forall_nodeSeq hr (Q := fun q ↦ ι q ∈ Ideal.map ι I₀)
        (fun j ↦ Ideal.mem_map_of_mem ι (hg_mem j).1) (Ideal.mem_map_of_mem ι ha_I0) idx
    apply le_antisymm ?_ hJ₀_le
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) ?_
    intro x hx
    have hx_m : x ∈ Ideal.span (Set.range (ι ∘ nodeTuple hr g a b)) :=
      hmax_g ▸ Ideal.map_mono hI₀_le hx
    have hsp_eq : Ideal.span (Set.range (ι ∘ nodeTuple hr g a b)) = J₀ ⊔ Ideal.span {ι b} := by
      rw [span_range_comp_nodeTuple,
        show J₀ = Ideal.span (Set.range (ι ∘ nodeSeq hr g a)) from rfl, span_range_comp_nodeSeq]
    rw [hsp_eq, Submodule.mem_sup] at hx_m
    obtain ⟨y, hy, z, hz, rfl⟩ := hx_m
    rw [Ideal.mem_span_singleton] at hz
    obtain ⟨q, rfl⟩ := hz
    have hq_mem : q ∈ Ideal.map ι I₀ := by
      have hprod : ι b * q ∈ Ideal.map ι I₀ := by
        have : ι b * q = (y + ι b * q) - y := by ring
        rw [this]
        exact Ideal.sub_mem _ hx (hJ₀_le hy)
      exact (hI₀R_prime.mem_or_mem hprod).resolve_left hb_nmem0
    exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
      (Submodule.mem_sup_right (Submodule.smul_mem_smul
        (hmR.symm ▸ Ideal.mem_map_of_mem ι (hI₁_le hb_I1)) hq_mem))
  have hspan_I₁ : Ideal.map ι I₁ = Ideal.span (Set.range (ι ∘ nodeSeq hr g b)) := by
    let J₁ := Ideal.span (Set.range (ι ∘ nodeSeq hr g b))
    have hJ₁_le : J₁ ≤ Ideal.map ι I₁ := by
      rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
      exact forall_nodeSeq hr (Q := fun q ↦ ι q ∈ Ideal.map ι I₁)
        (fun j ↦ Ideal.mem_map_of_mem ι (hg_mem j).2) (Ideal.mem_map_of_mem ι hb_I1) idx
    apply le_antisymm ?_ hJ₁_le
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) ?_
    intro x hx
    have hx_m : x ∈ Ideal.span (Set.range (ι ∘ nodeTuple hr g a b)) :=
      hmax_g ▸ Ideal.map_mono hI₁_le hx
    have hsp_eq : Ideal.span (Set.range (ι ∘ nodeTuple hr g a b)) = J₁ ⊔ Ideal.span {ι a} := by
      rw [span_range_comp_nodeTuple,
        show J₁ = Ideal.span (Set.range (ι ∘ nodeSeq hr g b)) from rfl,
        span_range_comp_nodeSeq, sup_assoc, sup_comm (Ideal.span {ι a}), ← sup_assoc]
    rw [hsp_eq, Submodule.mem_sup] at hx_m
    obtain ⟨y, hy, z, hz, rfl⟩ := hx_m
    rw [Ideal.mem_span_singleton] at hz
    obtain ⟨q, rfl⟩ := hz
    have hq_mem : q ∈ Ideal.map ι I₁ := by
      have hprod : ι a * q ∈ Ideal.map ι I₁ := by
        have : ι a * q = (y + ι a * q) - y := by ring
        rw [this]
        exact Ideal.sub_mem _ hx (hJ₁_le hy)
      exact (hI₁R_prime.mem_or_mem hprod).resolve_left ha_nmem1
    exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
      (Submodule.mem_sup_right (Submodule.smul_mem_smul
        (hmR.symm ▸ Ideal.mem_map_of_mem ι (hI₀_le ha_I0)) hq_mem))
  have hspan_inf : Ideal.map ι (I₀ ⊓ I₁) = Ideal.span (Set.range (ι ∘ nodeSeq hr g (a * b))) := by
    let Jg := Ideal.span (Set.range (ι ∘ g))
    have hJ0_eq : Ideal.map ι I₀ = Jg ⊔ Ideal.span {ι a} := by
      rw [hspan_I₀, span_range_comp_nodeSeq]
    have hJ1_eq : Ideal.map ι I₁ = Jg ⊔ Ideal.span {ι b} := by
      rw [hspan_I₁, span_range_comp_nodeSeq]
    have hJab_eq : Ideal.span (Set.range (ι ∘ nodeSeq hr g (a * b))) =
        Jg ⊔ Ideal.span {ι (a * b)} := by
      rw [span_range_comp_nodeSeq]
    apply le_antisymm
    · intro x hx
      have hx0 : x ∈ Ideal.map ι I₀ := Ideal.map_mono inf_le_left hx
      have hx1 : x ∈ Ideal.map ι I₁ := Ideal.map_mono inf_le_right hx
      rw [hJ1_eq, Submodule.mem_sup] at hx1
      obtain ⟨y, hy, z, hz, rfl⟩ := hx1
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨q, rfl⟩ := hz
      have hy0 : y ∈ Ideal.map ι I₀ := hJ0_eq.symm ▸ Submodule.mem_sup_left hy
      have hq0 : q ∈ Ideal.map ι I₀ := by
        have hprod : ι b * q ∈ Ideal.map ι I₀ := by
          have : ι b * q = (y + ι b * q) - y := by ring
          rw [this]; exact Ideal.sub_mem _ hx0 hy0
        exact (hI₀R_prime.mem_or_mem hprod).resolve_left hb_nmem0
      rw [hJ0_eq, Submodule.mem_sup] at hq0
      obtain ⟨u₀, hu₀, v₀, hv₀, rfl⟩ := hq0
      rw [Ideal.mem_span_singleton] at hv₀
      obtain ⟨w₀, rfl⟩ := hv₀
      rw [hJab_eq]
      have hsplit : y + ι b * (u₀ + ι a * w₀) =
          (y + ι b * u₀) + ι (a * b) * w₀ := by rw [map_mul]; ring
      rw [hsplit]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Ideal.add_mem _ hy (Ideal.mul_mem_left _ _ hu₀)))
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w₀, rfl⟩))
    · rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
      exact forall_nodeSeq hr (Q := fun q ↦ ι q ∈ Ideal.map ι (I₀ ⊓ I₁))
        (fun j ↦ Ideal.mem_map_of_mem ι (hg_mem j))
        (Ideal.mem_map_of_mem ι ⟨Ideal.mul_mem_right _ _ ha_I0, Ideal.mul_mem_left _ _ hb_I1⟩) idx
  exact ⟨g, a, b, hg_mem, ha_I0, hb_I1, hdet_g, hreg_ab, hreg_ba, hreg_mul,
    hspan_I₀, hspan_I₁, hspan_inf, hmax_g⟩

end NodeLocalRegSeq

end AlgebraicGeometry
