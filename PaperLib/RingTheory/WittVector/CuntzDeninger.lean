module

public import PaperLib.RingTheory.WittVector.Dwork
public import Mathlib.RingTheory.WittVector.Verschiebung
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.RingTheory.WittVector.Complete

/-!
# The Cuntz–Deninger Construction of `p`-Typical Witt Vectors

This module formalizes the Cuntz–Deninger ghost-space construction of `p`-typical Witt vectors:
the ambient operators `cuntzDeningerV`, `cuntzDeningerTeich`, and `piMap` on `ℕ → R`, the ghost
subgroups `cuntzDeningerX0 p R` ($\tilde{X}(R)$) and `cuntzDeningerX p R` ($X(R)$), the
unconditional equality `cuntzDeningerX p R = ghostMap.range`, $V$-filtration Hausdorffness and
precompleteness, the sharp quotient isomorphism `cuntzDeningerX0QuotEquivXQuot`, and the natural
equivalence `CuntzDeningerE p R ≃+ WittVector p R` via `MvPolynomial R ℤ`.

## Main declarations

* `WittVector.cuntzDeningerV`, `WittVector.cuntzDeningerTeich`, `WittVector.piMap`,
  `WittVector.ghostMap_verschiebung`, `WittVector.ghostMap_teichmuller`: ambient ghost ops.
* `WittVector.cuntzDeningerX0`, `WittVector.cuntzDeningerX`,
  `WittVector.mem_cuntzDeningerX_iff_mem_topologicalClosure`, `WittVector.cuntzDeningerX.V`,
  `WittVector.cuntzDeningerX.teich`, `WittVector.cuntzDeningerX.map`: ghost subgroups & ops.
* `WittVector.cuntzDeningerX_eq_range_ghostMap`, `WittVector.mem_range_iterate_cuntzDeningerV_iff`,
  `WittVector.isHausdorff_cuntzDeningerX`, `WittVector.isPrecomplete_cuntzDeningerX`,
  `WittVector.cuntzDeningerX0QuotEquivXQuot`, `WittVector.ghostToCuntzDeningerXEquiv`:
  unconditional ghost image, completeness, sharp quotient, and `p`-regular isomorphism.
* `WittVector.freePresentation`, `WittVector.freePresentationKer`, `WittVector.cuntzDeningerXI`,
  `WittVector.cuntzDeningerXI_eq_ghostMap_ker`, `WittVector.cuntzDeningerXI_eq_closure_ker`,
  `WittVector.CuntzDeningerE`, `WittVector.cuntzDeningerE.V`, `WittVector.cuntzDeningerE.teich`,
  `WittVector.cuntzDeningerE.map`, `WittVector.cuntzDeningerE.toX`,
  `WittVector.cuntzDeningerEEquiv`, `WittVector.cuntzDeningerEToXEquiv`,
  `WittVector.isSMulRegular_cuntzDeningerE`, `WittVector.isHausdorff_cuntzDeningerE`,
  `WittVector.isPrecomplete_cuntzDeningerE`, `WittVector.cuntzDeningerE_topologically_generated`,
  plus `[Nontrivial]` witnesses over `ℤ` and `ZMod p`.
-/

public section

namespace WittVector

/-- The `n`-fold iterate of an additive monoid endomorphism `φ : M →+ M`. -/
@[expose] def iterateAddHom {M : Type*} [AddCommMonoid M] (φ : M →+ M) : ℕ → (M →+ M)
  | 0 => AddMonoidHom.id M
  | n + 1 => φ.comp (iterateAddHom φ n)

@[simp, grind =] theorem iterateAddHom_apply {M : Type*} [AddCommMonoid M] (φ : M →+ M)
    (n : ℕ) (x : M) : iterateAddHom φ n x = φ^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change φ (iterateAddHom φ n x) = φ^[n + 1] x
    rw [ih, Function.iterate_succ_apply']

/-! ### 1. Ambient Ghost-Space Operations -/

section Ambient

variable (p : ℕ) (R : Type*) [NonAssocSemiring R]

/-- The Cuntz–Deninger Verschiebung endomorphism `(ℕ → R) →+ (ℕ → R)` sending `0 ↦ 0`
and `(n + 1) ↦ (p : R) * f n`. -/
@[expose] def cuntzDeningerV : (ℕ → R) →+ (ℕ → R) where
  toFun f n := match n with | 0 => 0 | k + 1 => (p : R) * f k
  map_zero' := funext fun n ↦ by cases n <;> simp
  map_add' _ _ := funext fun n ↦ by cases n <;> simp [mul_add]

/-- Definitional unfolding of `WittVector.cuntzDeningerV`. -/
theorem cuntzDeningerV_def (f : ℕ → R) :
    cuntzDeningerV p R f = fun n ↦ match n with | 0 => 0 | k + 1 => (p : R) * f k := rfl

variable {p R}

@[simp, grind =] theorem cuntzDeningerV_zero (f : ℕ → R) : cuntzDeningerV p R f 0 = 0 := rfl

@[simp, grind =] theorem cuntzDeningerV_succ (f : ℕ → R) (n : ℕ) :
    cuntzDeningerV p R f (n + 1) = (p : R) * f n := rfl

/-- Explicit coordinate formula for the `k`-th iterate of `cuntzDeningerV p R`. -/
theorem cuntzDeningerV_iterate_apply {R : Type*} [Semiring R] (k : ℕ) (f : ℕ → R) (i : ℕ) :
    ((cuntzDeningerV p R)^[k] f) i = if i < k then 0 else (p : R) ^ k * f (i - k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']; rcases i with _ | i
    · simp
    · simp only [cuntzDeningerV_succ, ih i, Nat.add_lt_add_iff_right, mul_ite, mul_zero,
        Nat.succ_sub_succ_eq_sub]
      split_ifs <;> [rfl; rw [pow_succ', mul_assoc]]

/-- The Cuntz–Deninger Teichmüller sequence `cuntzDeningerTeich p r : ℕ → R` given by
`n ↦ r ^ p ^ n`. -/
@[expose] def cuntzDeningerTeich (p : ℕ) {R : Type*} [Monoid R] (r : R) : ℕ → R :=
  fun n ↦ r ^ p ^ n

/-- Definitional unfolding of `WittVector.cuntzDeningerTeich`. -/
theorem cuntzDeningerTeich_def (p : ℕ) {R : Type*} [Monoid R] (r : R) :
    cuntzDeningerTeich p r = fun n ↦ r ^ p ^ n := rfl

@[simp, grind =] theorem cuntzDeningerTeich_apply (p : ℕ) {R : Type*} [Monoid R] (r : R)
    (n : ℕ) : cuntzDeningerTeich p r n = r ^ p ^ n := rfl

@[simp, grind =] theorem ghostMap_verschiebung [Fact p.Prime] {R : Type*} [CommRing R]
    (x : WittVector p R) : ghostMap (verschiebung x) = cuntzDeningerV p R (ghostMap x) := by
  refine funext fun n ↦ ?_
  cases n <;> simp [ghostComponent_zero_verschiebung, ghostComponent_verschiebung]

@[simp, grind =] theorem ghostMap_teichmuller [Fact p.Prime] {R : Type*} [CommRing R] (r : R) :
    ghostMap (teichmuller p r) = cuntzDeningerTeich p r := by ext n; simp

/-- `ghostMap` intertwines iterated Verschiebung `verschiebung^[n]` with
`(cuntzDeningerV p R)^[n]`. -/
theorem ghostMap_iterate_verschiebung [Fact p.Prime] {R : Type*} [CommRing R]
    (n : ℕ) (x : WittVector p R) :
    ghostMap (verschiebung^[n] x) = (cuntzDeningerV p R)^[n] (ghostMap x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ghostMap_verschiebung, ih]

end Ambient

section PiMap

variable {p : ℕ}

/-- Functorial coordinatewise map `piMap f : (ℕ → R) →+ (ℕ → S)` along `f : R →+* S`. -/
@[expose] def piMap {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S) :
    (ℕ → R) →+ (ℕ → S) where
  toFun g n := f (g n)
  map_zero' := funext fun _ ↦ map_zero f
  map_add' _ _ := funext fun _ ↦ map_add f _ _

/-- Definitional unfolding of `WittVector.piMap`. -/
theorem piMap_def {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (g : ℕ → R) : piMap f g = fun n ↦ f (g n) := rfl

@[simp, grind =] theorem piMap_apply {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (g : ℕ → R) (n : ℕ) : piMap f g n = f (g n) := rfl

@[simp, grind =] theorem piMap_id (R : Type*) [NonAssocSemiring R] :
    piMap (RingHom.id R) = AddMonoidHom.id (ℕ → R) := rfl

/-- `piMap` respects composition of ring homomorphisms. -/
theorem piMap_comp {R S T : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [NonAssocSemiring T]
    (g : S →+* T) (f : R →+* S) : (piMap g).comp (piMap f) = piMap (g.comp f) := rfl

@[simp, grind =] theorem piMap_cuntzDeningerV {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S) (g : ℕ → R) :
    piMap f (cuntzDeningerV p R g) = cuntzDeningerV p S (piMap f g) := by
  refine funext fun n ↦ ?_; cases n <;> simp

@[simp, grind =] theorem piMap_cuntzDeningerTeich {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (r : R) :
    piMap f (cuntzDeningerTeich p r) = cuntzDeningerTeich p (f r) := by ext n; simp

private theorem piMap_iterate_cuntzDeningerV {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] (f : R →+* S) (n : ℕ) (g : ℕ → R) :
    piMap f ((cuntzDeningerV p R)^[n] g) = (cuntzDeningerV p S)^[n] (piMap f g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', piMap_cuntzDeningerV, ih]

end PiMap

/-! ### 2. Subgroups `cuntzDeningerX0` ($\tilde{X}(R)$) and `cuntzDeningerX` ($X(R)$) -/

section Subgroups

variable (p : ℕ) (R : Type*) [CommRing R]

/-- The unclosed Cuntz–Deninger subgroup $\tilde{X}(R) \le \mathbb{N} \to R$ generated by
`(cuntzDeningerV p R)^[n] (cuntzDeningerTeich p r)`. -/
@[expose] def cuntzDeningerX0 : AddSubgroup (ℕ → R) :=
  AddSubgroup.closure
    {f : ℕ → R | ∃ (n : ℕ) (r : R), f = (cuntzDeningerV p R)^[n] (cuntzDeningerTeich p r)}

/-- Definitional unfolding of `WittVector.cuntzDeningerX0`. -/
theorem cuntzDeningerX0_def :
    cuntzDeningerX0 p R = AddSubgroup.closure
      {f : ℕ → R |
        ∃ (n : ℕ) (r : R), f = (cuntzDeningerV p R)^[n] (cuntzDeningerTeich p r)} := rfl

/-- The Cuntz–Deninger ghost subgroup $X(R) \le \mathbb{N} \to R$ consisting of sequences
approximated on every finite prefix by elements of `cuntzDeningerX0 p R`. -/
@[expose] def cuntzDeningerX : AddSubgroup (ℕ → R) where
  carrier := {f | ∀ N : ℕ, ∃ g ∈ cuntzDeningerX0 p R, ∀ i < N, g i = f i}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' {f₁ f₂} h₁ h₂ N := by
    obtain ⟨g₁, hg₁, ha₁⟩ := h₁ N; obtain ⟨g₂, hg₂, ha₂⟩ := h₂ N
    exact ⟨g₁ + g₂, add_mem hg₁ hg₂, fun i hi ↦ by simp [ha₁ i hi, ha₂ i hi]⟩
  neg_mem' {f} hf N := by
    obtain ⟨g, hg, ha⟩ := hf N; exact ⟨-g, neg_mem hg, fun i hi ↦ by simp [ha i hi]⟩

/-- Definitional unfolding of `WittVector.cuntzDeningerX`. -/
theorem cuntzDeningerX_def :
    (cuntzDeningerX p R : Set (ℕ → R)) =
      {f | ∀ N : ℕ, ∃ g ∈ cuntzDeningerX0 p R, ∀ i < N, g i = f i} := rfl

variable {p R}

@[simp, grind =] theorem mem_cuntzDeningerX_iff {f : ℕ → R} :
    f ∈ cuntzDeningerX p R ↔
      ∀ N : ℕ, ∃ g ∈ cuntzDeningerX0 p R, ∀ i < N, g i = f i := Iff.rfl

/-- Every iterated Verschiebung image `(cuntzDeningerV p R)^[n] (cuntzDeningerTeich p r)` lies in
`cuntzDeningerX0 p R`. -/
theorem iterate_cuntzDeningerV_teich_mem_cuntzDeningerX0 (n : ℕ) (r : R) :
    (cuntzDeningerV p R)^[n] (cuntzDeningerTeich p r) ∈ cuntzDeningerX0 p R :=
  AddSubgroup.subset_closure ⟨n, r, rfl⟩

variable (p R) in
/-- `cuntzDeningerX0 p R` is contained in `cuntzDeningerX p R`. -/
theorem cuntzDeningerX0_le_cuntzDeningerX : cuntzDeningerX0 p R ≤ cuntzDeningerX p R :=
  fun f hf _ ↦ ⟨f, hf, fun _ _ ↦ rfl⟩

/-- When `R` carries the discrete topology, `cuntzDeningerX p R` is the product topological
closure of `cuntzDeningerX0 p R`. -/
theorem mem_cuntzDeningerX_iff_mem_topologicalClosure [TopologicalSpace R] [DiscreteTopology R]
    (f : ℕ → R) :
    f ∈ cuntzDeningerX p R ↔ f ∈ (cuntzDeningerX0 p R).topologicalClosure := by
  rw [mem_cuntzDeningerX_iff, ← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe,
    mem_closure_iff_nhds]
  refine ⟨fun h U hU ↦ ?_, fun h N ↦ ?_⟩
  · rw [nhds_pi, Filter.mem_pi'] at hU; rcases hU with ⟨I, t, ht, hsub⟩
    obtain ⟨g, hg, hagree⟩ := h (I.sup Nat.succ)
    refine ⟨g, hsub fun i hi ↦ ?_, hg⟩
    rw [hagree i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup hi))]
    exact mem_of_mem_nhds (ht i)
  · let U : Set (ℕ → R) := {g | ∀ i < N, g i = f i}
    have hUopen : IsOpen U := by
      have hfin : U = ⋂ i : Fin N, (fun g : ℕ → R ↦ g (i : ℕ)) ⁻¹' {f i} := by
        ext g; simp [U, Fin.forall_iff]
      rw [hfin]
      exact isOpen_iInter_of_finite fun i : Fin N ↦
        (isOpen_discrete _).preimage (continuous_apply (i : ℕ))
    obtain ⟨g, hgU, hg0⟩ := h U (hUopen.mem_nhds fun _ _ ↦ rfl)
    exact ⟨g, hg0, hgU⟩

/-- `cuntzDeningerX0 p R` is stable under `cuntzDeningerV p R`. -/
theorem cuntzDeningerV_mem_cuntzDeningerX0 {f : ℕ → R} (hf : f ∈ cuntzDeningerX0 p R) :
    cuntzDeningerV p R f ∈ cuntzDeningerX0 p R := by
  induction hf using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨n, r, rfl⟩
    rw [← Function.iterate_succ_apply' (cuntzDeningerV p R) n]
    exact iterate_cuntzDeningerV_teich_mem_cuntzDeningerX0 (n + 1) r
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | neg _ _ ih => rw [map_neg]; exact neg_mem ih

/-- `cuntzDeningerX p R` is stable under `cuntzDeningerV p R`. -/
theorem cuntzDeningerV_mem_cuntzDeningerX {f : ℕ → R} (hf : f ∈ cuntzDeningerX p R) :
    cuntzDeningerV p R f ∈ cuntzDeningerX p R := fun N ↦ by
  obtain ⟨g, hg, hagree⟩ := hf N
  refine ⟨cuntzDeningerV p R g, cuntzDeningerV_mem_cuntzDeningerX0 hg, fun i hi ↦ ?_⟩
  rcases i with _ | i <;> [rfl; simp [hagree i (Nat.lt_of_succ_lt hi)]]

private theorem piMap_mem_cuntzDeningerX0 {S : Type*} [CommRing S] (f : R →+* S) {g : ℕ → R}
    (hg : g ∈ cuntzDeningerX0 p R) : piMap f g ∈ cuntzDeningerX0 p S := by
  induction hg using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨n, r, rfl⟩
    rw [piMap_iterate_cuntzDeningerV, piMap_cuntzDeningerTeich]
    exact iterate_cuntzDeningerV_teich_mem_cuntzDeningerX0 n (f r)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | neg _ _ ih => rw [map_neg]; exact neg_mem ih

/-- `cuntzDeningerX` is functorial under `piMap f` for `f : R →+* S`. -/
theorem piMap_mem_cuntzDeningerX {S : Type*} [CommRing S] (f : R →+* S) {g : ℕ → R}
    (hg : g ∈ cuntzDeningerX p R) : piMap f g ∈ cuntzDeningerX p S := fun N ↦ by
  obtain ⟨y, hy, hagree⟩ := hg N
  exact ⟨piMap f y, piMap_mem_cuntzDeningerX0 f hy, fun i hi ↦ congrArg f (hagree i hi)⟩

variable (p R) in
/-- Restricted Verschiebung endomorphism `cuntzDeningerX.V p R : cuntzDeningerX p R →+
cuntzDeningerX p R`. -/
@[expose] def cuntzDeningerX.V : cuntzDeningerX p R →+ cuntzDeningerX p R where
  toFun x := ⟨cuntzDeningerV p R x.1, cuntzDeningerV_mem_cuntzDeningerX x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Definitional unfolding of `WittVector.cuntzDeningerX.V`. -/
theorem cuntzDeningerX.V_def (x : cuntzDeningerX p R) :
    (cuntzDeningerX.V p R x : ℕ → R) = cuntzDeningerV p R x := rfl

@[simp, grind =] theorem cuntzDeningerX.coe_V (x : cuntzDeningerX p R) :
    (cuntzDeningerX.V p R x : ℕ → R) = cuntzDeningerV p R x := rfl

@[simp, grind =] theorem cuntzDeningerX.coe_iterate_V (n : ℕ) (x : cuntzDeningerX p R) :
    ((cuntzDeningerX.V p R)^[n] x : ℕ → R) = (cuntzDeningerV p R)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cuntzDeningerX.coe_V, ih]

variable (p R) in
/-- Restricted Teichmüller map `cuntzDeningerX.teich p R : R → cuntzDeningerX p R`. -/
@[expose] def cuntzDeningerX.teich (r : R) : cuntzDeningerX p R :=
  ⟨cuntzDeningerTeich p r,
    cuntzDeningerX0_le_cuntzDeningerX p R (iterate_cuntzDeningerV_teich_mem_cuntzDeningerX0 0 r)⟩

/-- Definitional unfolding of `WittVector.cuntzDeningerX.teich`. -/
theorem cuntzDeningerX.teich_def (r : R) :
    (cuntzDeningerX.teich p R r : ℕ → R) = cuntzDeningerTeich p r := rfl

@[simp, grind =] theorem cuntzDeningerX.coe_teich (r : R) :
    (cuntzDeningerX.teich p R r : ℕ → R) = cuntzDeningerTeich p r := rfl

/-- Functorial pushforward `cuntzDeningerX.map f : cuntzDeningerX p R →+ cuntzDeningerX p S`
along `f : R →+* S`. -/
@[expose] def cuntzDeningerX.map {S : Type*} [CommRing S] (f : R →+* S) :
    cuntzDeningerX p R →+ cuntzDeningerX p S where
  toFun x := ⟨piMap f x.1, piMap_mem_cuntzDeningerX f x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Definitional unfolding of `WittVector.cuntzDeningerX.map`. -/
theorem cuntzDeningerX.map_def {S : Type*} [CommRing S] (f : R →+* S) (x : cuntzDeningerX p R) :
    (cuntzDeningerX.map (p := p) f x : ℕ → S) = piMap f x := rfl

@[simp, grind =] theorem cuntzDeningerX.coe_map {S : Type*} [CommRing S] (f : R →+* S)
    (x : cuntzDeningerX p R) : (cuntzDeningerX.map (p := p) f x : ℕ → S) = piMap f x := rfl

@[simp, grind =] theorem cuntzDeningerX.map_id :
    cuntzDeningerX.map (p := p) (RingHom.id R) = AddMonoidHom.id (cuntzDeningerX p R) := by
  ext x n; rfl

/-- `cuntzDeningerX.map` preserves composition of ring homomorphisms. -/
theorem cuntzDeningerX.map_comp {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (cuntzDeningerX.map (p := p) g).comp (cuntzDeningerX.map f) =
      cuntzDeningerX.map (g.comp f) := by ext x n; rfl

@[simp, grind =] theorem cuntzDeningerX.map_V {S : Type*} [CommRing S] (f : R →+* S)
    (x : cuntzDeningerX p R) :
    cuntzDeningerX.map (p := p) f (cuntzDeningerX.V p R x) =
      cuntzDeningerX.V p S (cuntzDeningerX.map f x) := Subtype.ext (piMap_cuntzDeningerV f x.1)

@[simp, grind =] theorem cuntzDeningerX.map_teich {S : Type*} [CommRing S] (f : R →+* S)
    (r : R) :
    cuntzDeningerX.map (p := p) f (cuntzDeningerX.teich p R r) =
      cuntzDeningerX.teich p S (f r) := Subtype.ext (piMap_cuntzDeningerTeich f r)

end Subgroups

/-! ### 3. Exact Image & $V$-Filtration Completeness of `cuntzDeningerX` -/

section ExactImage

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

private theorem coeff_zero_sub_teichmuller (u : WittVector p R) :
    (u - teichmuller p (u.coeff 0)).coeff 0 = 0 := by
  rw [← constantCoeff_apply, map_sub, constantCoeff_apply, constantCoeff_apply,
    teichmuller_coeff_zero, sub_self]

private noncomputable def teichTail (w : WittVector p R) : ℕ → WittVector p R :=
  Nat.rec w fun _ prev ↦ (prev - teichmuller p (prev.coeff 0)).shift 1

private theorem teichTail_step (w : WittVector p R) (n : ℕ) :
    teichTail w n - teichmuller p ((teichTail w n).coeff 0) =
      verschiebung (teichTail w (n + 1)) := by
  simpa [teichTail] using eq_iterate_verschiebung (n := 1) fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact coeff_zero_sub_teichmuller (teichTail w n)

private theorem eq_sum_teichTail (w : WittVector p R) (N : ℕ) :
    w = (∑ i ∈ Finset.range N, verschiebung^[i] (teichmuller p ((teichTail w i).coeff 0))) +
      verschiebung^[N] (teichTail w N) := by
  induction N with
  | zero => simp [teichTail]
  | succ N ih =>
    conv_rhs => rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    rw [Function.iterate_succ_apply verschiebung N]
    simp only [← iterateAddHom_apply, ← map_add, ← teichTail_step w N, add_sub_cancel]

/-- Every ghost image `ghostMap w` lies in `cuntzDeningerX p R`. -/
theorem ghostMap_mem_cuntzDeningerX (w : WittVector p R) :
    (ghostMap w : ℕ → R) ∈ cuntzDeningerX p R := fun N ↦ by
  let a := fun i ↦ (teichTail w i).coeff 0
  let g : ℕ → R :=
    ∑ i ∈ Finset.range N, (cuntzDeningerV p R)^[i] (cuntzDeningerTeich p (a i))
  refine ⟨g, sum_mem fun i _ ↦ iterate_cuntzDeningerV_teich_mem_cuntzDeningerX0 i (a i),
    fun k hk ↦ ?_⟩
  have hgw : (ghostMap (p := p) (R := R)) w =
      ghostMap ((∑ i ∈ Finset.range N, verschiebung^[i] (teichmuller p (a i))) +
        verschiebung^[N] (teichTail w N)) := congrArg ghostMap (eq_sum_teichTail w N)
  rw [map_add, map_sum] at hgw
  have hsum : (∑ i ∈ Finset.range N, ghostMap (verschiebung^[i] (teichmuller p (a i)))) = g :=
    Finset.sum_congr rfl fun i _ ↦ by rw [ghostMap_iterate_verschiebung, ghostMap_teichmuller]
  have hgk := congrFun hgw k
  rw [hsum, ghostMap_iterate_verschiebung, Pi.add_apply, cuntzDeningerV_iterate_apply] at hgk
  simp [hk] at hgk; exact hgk.symm

private theorem ghostComponent_mk_update_eq (w : WittVector p R) (k : ℕ) (a : R)
    (h : (p : R) ^ k * (a - w.coeff k) = 0) (i : ℕ) :
    ghostComponent i (mk p (Function.update w.coeff k a)) = ghostComponent i w := by
  rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mk]; by_cases hjk : j = k
  · subst hjk
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow a (w.coeff j) (p ^ (i - j))
    have hdiff : (p : R) ^ j * a ^ p ^ (i - j) - (p : R) ^ j * w.coeff j ^ p ^ (i - j) = 0 := by
      rw [← mul_sub, hq, ← mul_assoc, h, zero_mul]
    rw [Function.update_self, sub_eq_zero.mp hdiff]
  · rw [Function.update_of_ne hjk]

private theorem exists_next_stabilized_coeff (f : ℕ → R) (k : ℕ) (a : Fin k → R)
    (ha : ∀ N : ℕ, ∃ u : WittVector p R,
      (∀ i < N, ghostComponent i u = f i) ∧ ∀ j : Fin k, u.coeff j = a j) :
    ∃ ak : R, ∀ N : ℕ, ∃ u : WittVector p R, (∀ i < N, ghostComponent i u = f i) ∧
      ∀ j : Fin (k + 1), u.coeff j = (Fin.snoc a ak : Fin (k + 1) → R) j := by
  obtain ⟨v, hv_ghost, hv_coeff⟩ := ha (k + 1); refine ⟨v.coeff k, fun N ↦ ?_⟩
  obtain ⟨u, hu_ghost, hu_coeff⟩ := ha (max N (k + 1))
  have hgk : ghostComponent k v = ghostComponent k u :=
    (hv_ghost k (Nat.lt_succ_self k)).trans (hu_ghost k (lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_max_right N (k + 1)))).symm
  rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
    Finset.sum_range_succ, Finset.sum_range_succ, tsub_self, pow_zero, pow_one, pow_one] at hgk
  have hsum : (∑ j ∈ Finset.range k, (p : R) ^ j * v.coeff j ^ p ^ (k - j)) =
      ∑ j ∈ Finset.range k, (p : R) ^ j * u.coeff j ^ p ^ (k - j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [hv_coeff ⟨j, Finset.mem_range.mp hj⟩, hu_coeff ⟨j, Finset.mem_range.mp hj⟩]
  rw [hsum] at hgk
  have hpk : (p : R) ^ k * (v.coeff k - u.coeff k) = 0 := by
    rw [mul_sub, sub_eq_zero]; exact add_left_cancel hgk
  refine ⟨mk p (Function.update u.coeff k (v.coeff k)), fun i hi ↦ ?_, fun j ↦ ?_⟩
  · rw [ghostComponent_mk_update_eq u k (v.coeff k) hpk i]
    exact hu_ghost i (lt_of_lt_of_le hi (le_max_left N (k + 1)))
  · rw [coeff_mk]; refine Fin.lastCases (by simp) (fun j₀ ↦ ?_) j
    simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    rw [Function.update_of_ne (Nat.ne_of_lt j₀.isLt)]; exact hu_coeff j₀

/-- **Unconditional Cuntz–Deninger ghost image theorem**: over any commutative ring `R`,
`cuntzDeningerX p R` coincides with the additive range of `WittVector.ghostMap`. -/
theorem cuntzDeningerX_eq_range_ghostMap :
    cuntzDeningerX p R = (ghostMap (p := p) (R := R)).range.toAddSubgroup := by
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · let P : (k : ℕ) → (Fin k → R) → Prop := fun k a ↦
      ∀ N : ℕ, ∃ u : WittVector p R,
        (∀ i < N, ghostComponent i u = f i) ∧ ∀ j : Fin k, u.coeff j = a j
    have hP0 : P 0 Fin.elim0 := fun N ↦ by
      obtain ⟨g, hg0, hagree⟩ := hf N
      have hle : cuntzDeningerX0 p R ≤ (ghostMap (p := p) (R := R)).range.toAddSubgroup := by
        rw [cuntzDeningerX0_def, AddSubgroup.closure_le]
        rintro _ ⟨n, r, rfl⟩
        exact ⟨verschiebung^[n] (teichmuller p r), by
          change ghostMap (verschiebung^[n] (teichmuller p r)) = _
          rw [ghostMap_iterate_verschiebung, ghostMap_teichmuller]⟩
      obtain ⟨u, hu⟩ := hle hg0
      exact ⟨u, fun i hi ↦ by simpa [hagree i hi] using congrFun hu i,
        fun j ↦ j.elim0⟩
    let seq : (k : ℕ) → {a : Fin k → R // P k a} :=
      Nat.rec ⟨Fin.elim0, hP0⟩ fun k prev ↦
        let hnext := exists_next_stabilized_coeff f k prev.1 prev.2
        ⟨Fin.snoc prev.1 hnext.choose, hnext.choose_spec⟩
    have hseq_agree : ∀ {j k : ℕ} (hj : j ≤ k),
        (seq (k + 1)).1 ⟨j, Nat.lt_succ_of_le hj⟩ = (seq (j + 1)).1 (Fin.last j) := by
      intro j k hj
      induction k, hj using Nat.le_induction with
      | base => rfl
      | succ k hjk ih =>
        have hcast : (⟨j, Nat.lt_succ_of_le (Nat.le_succ_of_le hjk)⟩ : Fin (k + 2)) =
            (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1)).castSucc := rfl
        rw [hcast]; change (Fin.snoc (seq (k + 1)).1 _ : Fin (k + 2) → R) (Fin.castSucc _) = _
        rw [Fin.snoc_castSucc, ih]
    refine ⟨mk p fun k ↦ (seq (k + 1)).1 (Fin.last k), funext fun k ↦ ?_⟩
    obtain ⟨u, hu_ghost, hu_coeff⟩ := (seq (k + 1)).2 (k + 1)
    have hsum : ghostComponent k (mk p fun m ↦ (seq (m + 1)).1 (Fin.last m)) =
        ghostComponent k u := by
      rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_mk, hu_coeff ⟨j, Nat.lt_succ_of_le hjk⟩, hseq_agree hjk]
    rw [ghostMap_apply, hsum, hu_ghost k (Nat.lt_succ_self k)]
  · rintro _ ⟨w, rfl⟩; exact ghostMap_mem_cuntzDeningerX w

variable (p R) in
/-- Corestriction of `WittVector.ghostMap` to `cuntzDeningerX p R`. -/
@[expose] noncomputable def ghostToCuntzDeningerX : WittVector p R →+ cuntzDeningerX p R where
  toFun w := ⟨ghostMap w, ghostMap_mem_cuntzDeningerX w⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Definitional unfolding of `WittVector.ghostToCuntzDeningerX`. -/
theorem ghostToCuntzDeningerX_def (w : WittVector p R) :
    (ghostToCuntzDeningerX p R w : ℕ → R) = ghostMap w := rfl

@[simp, grind =] theorem coe_ghostToCuntzDeningerX (w : WittVector p R) :
    (ghostToCuntzDeningerX p R w : ℕ → R) = ghostMap w := rfl

/-- The ghost homomorphism `ghostToCuntzDeningerX p R : WittVector p R →+ cuntzDeningerX p R` is
surjective. -/
theorem ghostToCuntzDeningerX_surjective : Function.Surjective (ghostToCuntzDeningerX p R) := by
  rintro ⟨g, hg⟩
  have hmem : g ∈ (ghostMap (p := p) (R := R)).range.toAddSubgroup := by
    rw [← cuntzDeningerX_eq_range_ghostMap]; exact hg
  obtain ⟨w, hw⟩ := hmem; exact ⟨w, Subtype.ext hw⟩

@[simp, grind =] theorem ghostToCuntzDeningerX_verschiebung (w : WittVector p R) :
    ghostToCuntzDeningerX p R (verschiebung w) =
      cuntzDeningerX.V p R (ghostToCuntzDeningerX p R w) := Subtype.ext (ghostMap_verschiebung w)

@[simp, grind =] theorem ghostToCuntzDeningerX_teichmuller (r : R) :
    ghostToCuntzDeningerX p R (teichmuller p r) = cuntzDeningerX.teich p R r :=
  Subtype.ext (ghostMap_teichmuller r)

@[simp, grind =] theorem ghostToCuntzDeningerX_map {S : Type*} [CommRing S] (f : R →+* S)
    (w : WittVector p R) :
    ghostToCuntzDeningerX p S (WittVector.map f w) =
      cuntzDeningerX.map f (ghostToCuntzDeningerX p R w) := by
  ext n; simp [ghostMap_apply, ghostComponent_apply, aeval_wittPolynomial]

/-- Characterization of `V^n(cuntzDeningerX p R)` by vanishing of the first `n` coordinates. -/
theorem mem_range_iterate_cuntzDeningerV_iff (x : cuntzDeningerX p R) (n : ℕ) :
    (∀ i < n, x.1 i = 0) ↔ x ∈ (iterateAddHom (cuntzDeningerX.V p R) n).range := by
  rw [AddMonoidHom.mem_range]; refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := ghostToCuntzDeningerX_surjective x
    have hw_pref : ∀ k ≤ n, ∃ u : WittVector p R,
        ghostMap u = x.1 ∧ ∀ j < k, u.coeff j = 0 := by
      intro k hk; induction k with
      | zero => exact ⟨w, congrArg Subtype.val hw, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨u, hu_ghost, hu_coeff⟩ := ih (Nat.le_of_succ_le hk)
        have huk : ghostComponent k u = 0 := by simpa [hx k hk] using congrFun hu_ghost k
        rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ, tsub_self,
          pow_zero, pow_one] at huk
        have hsum : ∑ j ∈ Finset.range k, (p : R) ^ j * u.coeff j ^ p ^ (k - j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [hu_coeff j (Finset.mem_range.mp hj), zero_pow (pow_ne_zero _ hp.out.ne_zero),
              mul_zero]
        rw [hsum, zero_add] at huk
        have hpk : (p : R) ^ k * (0 - u.coeff k) = 0 := by rw [zero_sub, mul_neg, huk, neg_zero]
        refine ⟨mk p (Function.update u.coeff k 0), funext fun i ↦ ?_, fun j hj ↦ ?_⟩
        · rw [ghostMap_apply, ghostComponent_mk_update_eq u k 0 hpk i,
            ← ghostMap_apply, hu_ghost]
        · rw [coeff_mk]; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjk
          · simp
          · rw [Function.update_of_ne (Nat.ne_of_lt hjk)]; exact hu_coeff j hjk
    obtain ⟨u, hu_ghost, hu_coeff⟩ := hw_pref n le_rfl
    refine ⟨ghostToCuntzDeningerX p R (u.shift n), Subtype.ext ?_⟩
    rw [iterateAddHom_apply, cuntzDeningerX.coe_iterate_V, coe_ghostToCuntzDeningerX,
      ← ghostMap_iterate_verschiebung, ← eq_iterate_verschiebung hu_coeff, hu_ghost]
  · rintro ⟨y, rfl⟩ i hi
    rw [iterateAddHom_apply, cuntzDeningerX.coe_iterate_V, cuntzDeningerV_iterate_apply]; simp [hi]

/-- Hausdorffness of `cuntzDeningerX p R` for the `V`-filtration: `⋂_n V^n(X(R)) = {0}`. -/
theorem isHausdorff_cuntzDeningerX (x : cuntzDeningerX p R)
    (hx : ∀ n : ℕ, x ∈ (iterateAddHom (cuntzDeningerX.V p R) n).range) : x = 0 := by
  ext i
  exact (mem_range_iterate_cuntzDeningerV_iff x (i + 1)).mpr (hx (i + 1)) i (Nat.lt_succ_self i)

/-- Sequential Cauchy precompleteness of `cuntzDeningerX p R` for the `V`-filtration. -/
theorem isPrecomplete_cuntzDeningerX (f : ℕ → cuntzDeningerX p R)
    (hf : ∀ {m n : ℕ},
      m ≤ n → f n - f m ∈ (iterateAddHom (cuntzDeningerX.V p R) m).range) :
    ∃ L : cuntzDeningerX p R, ∀ n : ℕ,
      L - f n ∈ (iterateAddHom (cuntzDeningerX.V p R) n).range := by
  have hstab : ∀ {i m n : ℕ}, i < m → m ≤ n → (f n).1 i = (f m).1 i := fun him hmn ↦
    sub_eq_zero.mp ((mem_range_iterate_cuntzDeningerV_iff _ _).mpr (hf hmn) _ him)
  let Lfun : ℕ → R := fun i ↦ (f (i + 1)).1 i
  have hLmem : Lfun ∈ cuntzDeningerX p R := fun N ↦ by
    obtain ⟨g, hg, hagree⟩ := (f N).2 N
    exact ⟨g, hg, fun i hi ↦ (hagree i hi).trans (hstab (Nat.lt_succ_self i) hi)⟩
  let L : cuntzDeningerX p R := ⟨Lfun, hLmem⟩
  refine ⟨L, fun n ↦ (mem_range_iterate_cuntzDeningerV_iff (L - f n) n).mp fun i hi ↦ ?_⟩
  exact sub_eq_zero.mpr (hstab (Nat.lt_succ_self i) hi).symm

variable (p R) in
/-- Sharp quotient isomorphism: for every `n : ℕ`,
`cuntzDeningerX0 p R ⧸ (cuntzDeningerX0 p R ∩ V^n(cuntzDeningerX p R)) ≃+
cuntzDeningerX p R ⧸ V^n(cuntzDeningerX p R)`. -/
@[expose] noncomputable def cuntzDeningerX0QuotEquivXQuot (n : ℕ) :
    (cuntzDeningerX0 p R ⧸
        AddSubgroup.comap (AddSubgroup.inclusion (cuntzDeningerX0_le_cuntzDeningerX p R))
          (iterateAddHom (cuntzDeningerX.V p R) n).range) ≃+
      (cuntzDeningerX p R ⧸ (iterateAddHom (cuntzDeningerX.V p R) n).range) :=
  let Vn := (iterateAddHom (cuntzDeningerX.V p R) n).range
  let incl := AddSubgroup.inclusion (cuntzDeningerX0_le_cuntzDeningerX p R)
  let q : cuntzDeningerX0 p R →+ cuntzDeningerX p R ⧸ Vn := (QuotientAddGroup.mk' Vn).comp incl
  have hker : q.ker = AddSubgroup.comap incl Vn := by ext g; simp [q, QuotientAddGroup.eq_zero_iff]
  have hsurj : Function.Surjective q := fun y ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨g, hg, hagree⟩ := x.2 n; refine ⟨⟨g, hg⟩, ?_⟩
    change QuotientAddGroup.mk (incl ⟨g, hg⟩) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq, ← neg_mem_iff]
    exact (mem_range_iterate_cuntzDeningerV_iff _ n).mp fun i hi ↦ by simp [incl, hagree i hi]
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q hsurj)

variable (p) in
/-- Canonical additive isomorphism `WittVector p R ≃+ cuntzDeningerX p R` whenever `(p : R)` is
regular on `R`. -/
@[expose] noncomputable def ghostToCuntzDeningerXEquiv (hreg : IsSMulRegular R (p : R)) :
    WittVector p R ≃+ cuntzDeningerX p R :=
  AddEquiv.ofBijective (ghostToCuntzDeningerX p R)
    ⟨fun _ _ h ↦ ghostMap_injective_of_isSMulRegular hreg (congrArg Subtype.val h),
      ghostToCuntzDeningerX_surjective⟩

@[simp, grind =] theorem ghostToCuntzDeningerXEquiv_apply (hreg : IsSMulRegular R (p : R))
    (w : WittVector p R) : ghostToCuntzDeningerXEquiv p hreg w = ghostToCuntzDeningerX p R w := rfl

@[simp, grind =] theorem ghostToCuntzDeningerXEquiv_symm_ghostToCuntzDeningerX
    (hreg : IsSMulRegular R (p : R)) (w : WittVector p R) :
    (ghostToCuntzDeningerXEquiv p hreg).symm (ghostToCuntzDeningerX p R w) = w :=
  (ghostToCuntzDeningerXEquiv p hreg).symm_apply_apply w

end ExactImage

/-! ### 4. The Cuntz–Deninger Quotient `CuntzDeningerE p R` and Functorial Equivalence -/

section Presentation

/-- Free polynomial presentation `freePresentation R : MvPolynomial R ℤ →+* R` evaluating `X r`
at `r : R`. -/
@[expose] noncomputable def freePresentation (R : Type*) [CommRing R] :
    MvPolynomial R ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) id

/-- Definitional unfolding of `WittVector.freePresentation`. -/
theorem freePresentation_def (R : Type*) [CommRing R] :
    freePresentation R = MvPolynomial.eval₂Hom (Int.castRingHom R) id := rfl

@[simp, grind =] theorem freePresentation_X {R : Type*} [CommRing R] (r : R) :
    freePresentation R (MvPolynomial.X r) = r := MvPolynomial.eval₂Hom_X' _ _ r

/-- The canonical free presentation `freePresentation R : MvPolynomial R ℤ →+* R` is surjective. -/
theorem freePresentation_surjective (R : Type*) [CommRing R] :
    Function.Surjective (freePresentation R) :=
  fun r ↦ ⟨MvPolynomial.X r, freePresentation_X r⟩

/-- Kernel ideal of `freePresentation R : MvPolynomial R ℤ →+* R`. -/
@[expose] noncomputable def freePresentationKer (R : Type*) [CommRing R] :
    Ideal (MvPolynomial R ℤ) := RingHom.ker (freePresentation R)

/-- Definitional unfolding of `WittVector.freePresentationKer`. -/
theorem freePresentationKer_def (R : Type*) [CommRing R] :
    freePresentationKer R = RingHom.ker (freePresentation R) := rfl

@[simp, grind =] theorem mem_freePresentationKer_iff {R : Type*} [CommRing R]
    (a : MvPolynomial R ℤ) : a ∈ freePresentationKer R ↔ freePresentation R a = 0 :=
  RingHom.mem_ker

private theorem freePresentation_comp_rename {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : MvPolynomial R ℤ) :
    freePresentation S (MvPolynomial.rename f a) = f (freePresentation R a) :=
  DFunLike.congr_fun
    (MvPolynomial.ringHom_ext
      (f := (freePresentation S).comp (MvPolynomial.rename f).toRingHom)
      (g := f.comp (freePresentation R))
      (fun n ↦ by simp [freePresentation_def]) (fun r ↦ by simp [freePresentation_def])) a

/-- For any prime `p`, multiplication by `p` is injective on `MvPolynomial R ℤ`. -/
theorem isSMulRegular_mvPolynomial_int (p : ℕ) [hp : Fact p.Prime] (R : Type*) :
    IsSMulRegular (MvPolynomial R ℤ) (p : MvPolynomial R ℤ) := by
  intro a b hab; ext d
  have hd := congrArg (fun q : MvPolynomial R ℤ ↦ q.coeff d) hab
  simp only [smul_eq_mul, show (p : MvPolynomial R ℤ) = MvPolynomial.C (p : ℤ) by simp,
    MvPolynomial.coeff_C_mul] at hd
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero) hd

variable (p : ℕ) (R : Type*) [CommRing R]

/-- Unclosed subgroup of `cuntzDeningerX p (MvPolynomial R ℤ)` generated by differences
`V^n ⟨a⟩ - V^n ⟨b⟩` for `a - b ∈ freePresentationKer R`. -/
@[expose] noncomputable def cuntzDeningerXIGen :
    AddSubgroup (cuntzDeningerX p (MvPolynomial R ℤ)) :=
  AddSubgroup.closure
    {x | ∃ (n : ℕ) (a b : MvPolynomial R ℤ), a - b ∈ freePresentationKer R ∧
      x = (cuntzDeningerX.V p (MvPolynomial R ℤ))^[n]
        (cuntzDeningerX.teich p (MvPolynomial R ℤ) a) -
        (cuntzDeningerX.V p (MvPolynomial R ℤ))^[n]
          (cuntzDeningerX.teich p (MvPolynomial R ℤ) b)}

/-- Relation subgroup `cuntzDeningerXI p R ≤ cuntzDeningerX p (MvPolynomial R ℤ)` given by the
prefix-closure of `cuntzDeningerXIGen p R`. -/
@[expose] noncomputable def cuntzDeningerXI :
    AddSubgroup (cuntzDeningerX p (MvPolynomial R ℤ)) where
  carrier := {x | ∀ N : ℕ, ∃ g ∈ cuntzDeningerXIGen p R,
    ∀ i < N, (g : ℕ → MvPolynomial R ℤ) i = (x : ℕ → MvPolynomial R ℤ) i}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' {x₁ x₂} h₁ h₂ N := by
    obtain ⟨g₁, hg₁, ha₁⟩ := h₁ N; obtain ⟨g₂, hg₂, ha₂⟩ := h₂ N
    exact ⟨g₁ + g₂, add_mem hg₁ hg₂, fun i hi ↦ by simp [ha₁ i hi, ha₂ i hi]⟩
  neg_mem' {x} hx N := by
    obtain ⟨g, hg, ha⟩ := hx N; exact ⟨-g, neg_mem hg, fun i hi ↦ by simp [ha i hi]⟩

/-- Definitional unfolding of `WittVector.cuntzDeningerXI`. -/
theorem cuntzDeningerXI_def :
    (cuntzDeningerXI p R : Set (cuntzDeningerX p (MvPolynomial R ℤ))) =
      {x : cuntzDeningerX p (MvPolynomial R ℤ) | ∀ N : ℕ, ∃ g ∈ cuntzDeningerXIGen p R,
        ∀ i < N, (g : ℕ → MvPolynomial R ℤ) i = (x : ℕ → MvPolynomial R ℤ) i} := rfl

/-- Unclosed subgroup of `cuntzDeningerX p (MvPolynomial R ℤ)` generated by single terms
`V^n ⟨a⟩` for `a ∈ freePresentationKer R`. -/
@[expose] noncomputable def cuntzDeningerXIKerGen :
    AddSubgroup (cuntzDeningerX p (MvPolynomial R ℤ)) :=
  AddSubgroup.closure
    {x | ∃ (n : ℕ) (a : MvPolynomial R ℤ), a ∈ freePresentationKer R ∧
      x = (cuntzDeningerX.V p (MvPolynomial R ℤ))^[n]
        (cuntzDeningerX.teich p (MvPolynomial R ℤ) a)}

private theorem cuntzDeningerXIKerGen_le_cuntzDeningerXIGen [hp : Fact p.Prime] :
    cuntzDeningerXIKerGen p R ≤ cuntzDeningerXIGen p R := by
  rw [cuntzDeningerXIKerGen, AddSubgroup.closure_le]
  rintro x ⟨n, a, ha, rfl⟩
  refine AddSubgroup.subset_closure ⟨n, a, 0, by simpa using ha, ?_⟩
  have hzero : (cuntzDeningerX.V p (MvPolynomial R ℤ))^[n]
      (cuntzDeningerX.teich p (MvPolynomial R ℤ) 0) = 0 := by
    ext i; rw [cuntzDeningerX.coe_iterate_V, cuntzDeningerV_iterate_apply]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  rw [hzero, sub_zero]

private theorem wittVector_map_iterate_verschiebung_teich [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] (φ : A →+* B) (n : ℕ) (a : A) :
    WittVector.map φ (verschiebung^[n] (teichmuller p a)) =
      verschiebung^[n] (teichmuller p (φ a)) := by
  induction n with
  | zero => simp [map_teichmuller]
  | succ n ih =>
    rw [Function.iterate_succ_apply', map_verschiebung, ih, Function.iterate_succ_apply']

private theorem cuntzDeningerXIGen_le_ker_wittVectorMap [Fact p.Prime] :
    cuntzDeningerXIGen p R ≤
      AddSubgroup.map (ghostToCuntzDeningerX p (MvPolynomial R ℤ))
        (RingHom.ker (WittVector.map (p := p) (freePresentation R))).toAddSubgroup := by
  rw [cuntzDeningerXIGen, AddSubgroup.closure_le]
  rintro x ⟨n, a, b, hab, rfl⟩
  refine ⟨verschiebung^[n] (teichmuller p a) - verschiebung^[n] (teichmuller p b), ?_, ?_⟩
  · change WittVector.map (freePresentation R) _ = 0
    have hfa : freePresentation R a = freePresentation R b :=
      sub_eq_zero.mp (by simpa [← map_sub] using (mem_freePresentationKer_iff _).mp hab)
    rw [map_sub, wittVector_map_iterate_verschiebung_teich,
      wittVector_map_iterate_verschiebung_teich, hfa, sub_self]
  · ext i; simp [ghostMap_iterate_verschiebung]

private theorem coeff_eq_of_forall_lt_ghostComponent_eq {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S] (hreg : IsSMulRegular S (p : S))
    {u w : WittVector p S} {N : ℕ} (h : ∀ i < N, ghostComponent i u = ghostComponent i w) :
    ∀ i < N, u.coeff i = w.coeff i := by
  intro i hi; induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hm := h i hi
    rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
      Finset.sum_range_succ, Finset.sum_range_succ, tsub_self, pow_zero, pow_one, pow_one] at hm
    have hsum : ∑ j ∈ Finset.range i, (p : S) ^ j * u.coeff j ^ p ^ (i - j) =
        ∑ j ∈ Finset.range i, (p : S) ^ j * w.coeff j ^ p ^ (i - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [ih j (Finset.mem_range.mp hj) (lt_trans (Finset.mem_range.mp hj) hi)]
    rw [hsum] at hm; exact (hreg.pow i) (by simpa only [smul_eq_mul] using add_left_cancel hm)

private theorem exists_teichmuller_sum_ker_add_iterate_verschiebung [Fact p.Prime]
    {w : WittVector p (MvPolynomial R ℤ)}
    (hw : w ∈ RingHom.ker (WittVector.map (p := p) (freePresentation R))) (N : ℕ) :
    ∃ g ∈ cuntzDeningerXIKerGen p R,
      ∀ i < N, (g : ℕ → MvPolynomial R ℤ) i = ghostMap w i := by
  let S := MvPolynomial R ℤ
  let a : ℕ → S := fun n ↦ (teichTail w n).coeff 0
  have htail_ker : ∀ n : ℕ,
      teichTail w n ∈ RingHom.ker (WittVector.map (p := p) (freePresentation R)) := fun n ↦ by
    induction n with
    | zero => exact hw
    | succ n ih =>
      change WittVector.map (freePresentation R) (teichTail w (n + 1)) = 0
      have h0 : freePresentation R (a n) = 0 := by
        have hc := congrArg (fun z : WittVector p R ↦ z.coeff 0) ih
        simpa [map_coeff, zero_coeff] using hc
      have hm := congrArg (WittVector.map (freePresentation R)) (teichTail_step w n)
      rw [map_sub, map_teichmuller, h0, teichmuller_zero, sub_zero, ih, map_verschiebung] at hm
      exact verschiebung_injective p R (hm.symm.trans (map_zero verschiebung).symm)
  let g : cuntzDeningerX p S :=
    ∑ i ∈ Finset.range N, (cuntzDeningerX.V p S)^[i] (cuntzDeningerX.teich p S (a i))
  refine ⟨g, sum_mem fun i _ ↦ AddSubgroup.subset_closure ⟨i, a i, by
    have hc := congrArg (fun z : WittVector p R ↦ z.coeff 0) (htail_ker i)
    simpa [map_coeff, zero_coeff] using hc, rfl⟩, fun k hk ↦ ?_⟩
  have hgw := congrArg (ghostToCuntzDeningerX p S) (eq_sum_teichTail w N)
  rw [map_add, map_sum] at hgw
  have hsum : (∑ i ∈ Finset.range N,
      ghostToCuntzDeningerX p S (verschiebung^[i] (teichmuller p (a i)))) = g :=
    Finset.sum_congr rfl fun i _ ↦ Subtype.ext (funext fun j ↦ by
      rw [coe_ghostToCuntzDeningerX, ghostMap_iterate_verschiebung, ghostMap_teichmuller,
        cuntzDeningerX.coe_iterate_V, cuntzDeningerX.coe_teich])
  have hgk := congrArg (fun z : cuntzDeningerX p S ↦ z.1 k) hgw
  rw [hsum, AddSubgroup.coe_add, Pi.add_apply, coe_ghostToCuntzDeningerX,
    coe_ghostToCuntzDeningerX, ghostMap_iterate_verschiebung,
    cuntzDeningerV_iterate_apply] at hgk
  simp [hk] at hgk; exact hgk.symm

/-- Under `WittVector p (MvPolynomial R ℤ) ≃+ cuntzDeningerX p (MvPolynomial R ℤ)`,
`cuntzDeningerXI p R` corresponds **exactly** to the kernel of
`WittVector.map (freePresentation R)`. -/
theorem cuntzDeningerXI_eq_ghostMap_ker [Fact p.Prime] :
    cuntzDeningerXI p R =
      AddSubgroup.map (ghostToCuntzDeningerX p (MvPolynomial R ℤ))
        (RingHom.ker (WittVector.map (p := p) (freePresentation R))).toAddSubgroup := by
  let S := MvPolynomial R ℤ; let hreg := isSMulRegular_mvPolynomial_int p R
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · let w := (ghostToCuntzDeningerXEquiv p hreg).symm x
    refine ⟨w, ?_, (ghostToCuntzDeningerXEquiv p hreg).apply_symm_apply x⟩
    change WittVector.map (freePresentation R) w = 0
    ext i; rw [map_coeff, zero_coeff]
    obtain ⟨g, hg, hagree⟩ := hx (i + 1)
    obtain ⟨u, hu_ker, hu_eq⟩ := cuntzDeningerXIGen_le_ker_wittVectorMap p R hg
    have hghost : ∀ j < i + 1, ghostComponent j u = ghostComponent j w := fun j hj ↦ by
      have hg_eq := congrArg (fun z : cuntzDeningerX p S ↦ z.1 j) hu_eq
      have hw_eq := congrArg (fun z : cuntzDeningerX p S ↦ z.1 j)
        ((ghostToCuntzDeningerXEquiv p hreg).apply_symm_apply x)
      rw [ghostToCuntzDeningerXEquiv_apply, coe_ghostToCuntzDeningerX] at hw_eq
      simpa [ghostMap_apply] using hg_eq.trans ((hagree j hj).trans hw_eq.symm)
    rw [← coeff_eq_of_forall_lt_ghostComponent_eq hreg hghost i (Nat.lt_succ_self i)]
    have hu0 := congrArg (fun z : WittVector p R ↦ z.coeff i) hu_ker
    simpa [map_coeff, zero_coeff] using hu0
  · rintro _ ⟨w, hw, rfl⟩ N
    obtain ⟨g, hg, hagree⟩ := exists_teichmuller_sum_ker_add_iterate_verschiebung p R hw N
    exact ⟨g, cuntzDeningerXIKerGen_le_cuntzDeningerXIGen p R hg, hagree⟩

/-- `cuntzDeningerXI p R` also coincides with the prefix-closure of `cuntzDeningerXIKerGen p R`.
-/
theorem cuntzDeningerXI_eq_closure_ker [Fact p.Prime] :
    (cuntzDeningerXI p R : Set (cuntzDeningerX p (MvPolynomial R ℤ))) =
      {x : cuntzDeningerX p (MvPolynomial R ℤ) | ∀ N : ℕ, ∃ g ∈ cuntzDeningerXIKerGen p R,
        ∀ i < N, (g : ℕ → MvPolynomial R ℤ) i = (x : ℕ → MvPolynomial R ℤ) i} := by
  ext x; refine ⟨fun hx N ↦ ?_, fun hx N ↦ ?_⟩
  · rw [cuntzDeningerXI_eq_ghostMap_ker] at hx; rcases hx with ⟨w, hw, rfl⟩
    exact exists_teichmuller_sum_ker_add_iterate_verschiebung p R hw N
  · obtain ⟨g, hg, hagree⟩ := hx N
    exact ⟨g, cuntzDeningerXIKerGen_le_cuntzDeningerXIGen p R hg, hagree⟩

/-- The Cuntz–Deninger quotient `CuntzDeningerE p R := cuntzDeningerX p (MvPolynomial R ℤ) ⧸
cuntzDeningerXI p R`. -/
@[expose] def CuntzDeningerE : Type _ :=
  cuntzDeningerX p (MvPolynomial R ℤ) ⧸ cuntzDeningerXI p R

/-- Additive commutative group structure on `CuntzDeningerE p R`. -/
noncomputable instance instAddCommGroupCuntzDeningerE : AddCommGroup (CuntzDeningerE p R) :=
  QuotientAddGroup.Quotient.addCommGroup (cuntzDeningerXI p R)

/-- Definitional unfolding of `WittVector.CuntzDeningerE`. -/
theorem cuntzDeningerE_def :
    CuntzDeningerE p R = (cuntzDeningerX p (MvPolynomial R ℤ) ⧸ cuntzDeningerXI p R) := rfl

/-- Quotient projection `cuntzDeningerX p (MvPolynomial R ℤ) →+ CuntzDeningerE p R`. -/
@[expose] noncomputable def cuntzDeningerE.mk :
    cuntzDeningerX p (MvPolynomial R ℤ) →+ CuntzDeningerE p R :=
  QuotientAddGroup.mk' (cuntzDeningerXI p R)

/-- The quotient projection `cuntzDeningerE.mk p R` is surjective. -/
theorem cuntzDeningerE.mk_surjective : Function.Surjective (cuntzDeningerE.mk p R) :=
  QuotientAddGroup.mk_surjective

/-- `cuntzDeningerXI p R` is stable under `cuntzDeningerX.V`. -/
theorem cuntzDeningerV_mem_cuntzDeningerXI {x : cuntzDeningerX p (MvPolynomial R ℤ)}
    (hx : x ∈ cuntzDeningerXI p R) :
    cuntzDeningerX.V p (MvPolynomial R ℤ) x ∈ cuntzDeningerXI p R := fun N ↦ by
  obtain ⟨g, hg, hagree⟩ := hx N
  have hVg : cuntzDeningerX.V p (MvPolynomial R ℤ) g ∈ cuntzDeningerXIGen p R := by
    clear hagree; induction hg using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨n, a, b, hab, rfl⟩
      rw [map_sub, ← Function.iterate_succ_apply' (cuntzDeningerX.V p (MvPolynomial R ℤ)) n,
        ← Function.iterate_succ_apply' (cuntzDeningerX.V p (MvPolynomial R ℤ)) n]
      exact AddSubgroup.subset_closure ⟨n + 1, a, b, hab, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
    | neg _ _ ih => rw [map_neg]; exact neg_mem ih
  refine ⟨cuntzDeningerX.V p (MvPolynomial R ℤ) g, hVg, fun i hi ↦ ?_⟩
  rcases i with _ | i <;> [rfl; simp [hagree i (Nat.lt_of_succ_lt hi)]]

/-- Verschiebung endomorphism `cuntzDeningerE.V p R : CuntzDeningerE p R →+ CuntzDeningerE p R`.
-/
@[expose] noncomputable def cuntzDeningerE.V : CuntzDeningerE p R →+ CuntzDeningerE p R :=
  QuotientAddGroup.map (cuntzDeningerXI p R) (cuntzDeningerXI p R)
    (cuntzDeningerX.V p (MvPolynomial R ℤ))
    (fun _ hx ↦ cuntzDeningerV_mem_cuntzDeningerXI p R hx)

@[simp, grind =] theorem cuntzDeningerE.V_mk (x : cuntzDeningerX p (MvPolynomial R ℤ)) :
    cuntzDeningerE.V p R (cuntzDeningerE.mk p R x) =
      cuntzDeningerE.mk p R (cuntzDeningerX.V p (MvPolynomial R ℤ) x) := rfl

/-- Teichmüller map `cuntzDeningerE.teich p R : R → CuntzDeningerE p R`. -/
@[expose] noncomputable def cuntzDeningerE.teich (r : R) : CuntzDeningerE p R :=
  cuntzDeningerE.mk p R (cuntzDeningerX.teich p (MvPolynomial R ℤ) (MvPolynomial.X r))

variable {p R}

/-- Functorial renaming along `f : R →+* S` preserves `cuntzDeningerXI`. -/
theorem rename_mem_cuntzDeningerXI {S : Type*} [CommRing S] (f : R →+* S)
    {x : cuntzDeningerX p (MvPolynomial R ℤ)} (hx : x ∈ cuntzDeningerXI p R) :
    cuntzDeningerX.map (MvPolynomial.rename f).toRingHom x ∈ cuntzDeningerXI p S := fun N ↦ by
  obtain ⟨g, hg, hagree⟩ := hx N
  have hmg : cuntzDeningerX.map (MvPolynomial.rename f).toRingHom g ∈ cuntzDeningerXIGen p S := by
    clear hagree; induction hg using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨n, a, b, hab, rfl⟩
      have hker : MvPolynomial.rename f a - MvPolynomial.rename f b ∈ freePresentationKer S := by
        rw [mem_freePresentationKer_iff, map_sub, freePresentation_comp_rename,
          freePresentation_comp_rename, ← map_sub f, ← map_sub (freePresentation R),
          (mem_freePresentationKer_iff _).mp hab, map_zero]
      refine AddSubgroup.subset_closure ⟨n, MvPolynomial.rename f a, MvPolynomial.rename f b,
        hker, ?_⟩
      ext i
      simp only [map_sub, AddSubgroup.coe_sub, Pi.sub_apply, cuntzDeningerX.coe_map, piMap_apply,
        cuntzDeningerX.coe_iterate_V, cuntzDeningerV_iterate_apply, cuntzDeningerX.coe_teich,
        cuntzDeningerTeich_apply]
      split_ifs <;> simp
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
    | neg _ _ ih => rw [map_neg]; exact neg_mem ih
  exact ⟨cuntzDeningerX.map (MvPolynomial.rename f).toRingHom g, hmg, fun i hi ↦ by
    simp [hagree i hi]⟩

variable (p) in
/-- Functorial pushforward `cuntzDeningerE.map f : CuntzDeningerE p R →+ CuntzDeningerE p S`
along `f : R →+* S`. -/
@[expose] noncomputable def cuntzDeningerE.map {S : Type*} [CommRing S] (f : R →+* S) :
    CuntzDeningerE p R →+ CuntzDeningerE p S :=
  QuotientAddGroup.map (cuntzDeningerXI p R) (cuntzDeningerXI p S)
    (cuntzDeningerX.map (MvPolynomial.rename f).toRingHom)
    (fun _ hx ↦ rename_mem_cuntzDeningerXI f hx)

@[simp, grind =] theorem cuntzDeningerE.map_mk {S : Type*} [CommRing S] (f : R →+* S)
    (x : cuntzDeningerX p (MvPolynomial R ℤ)) :
    cuntzDeningerE.map p f (cuntzDeningerE.mk p R x) =
      cuntzDeningerE.mk p S (cuntzDeningerX.map (MvPolynomial.rename f).toRingHom x) := rfl

@[simp, grind =] theorem cuntzDeningerE.map_id :
    cuntzDeningerE.map p (RingHom.id R) = AddMonoidHom.id (CuntzDeningerE p R) := by
  ext q; obtain ⟨x, rfl⟩ := cuntzDeningerE.mk_surjective p R q
  rw [cuntzDeningerE.map_mk, AddMonoidHom.id_apply]; congr 1; ext i; simp [MvPolynomial.rename_id]

/-- `cuntzDeningerE.map` respects composition of ring homomorphisms. -/
theorem cuntzDeningerE.map_comp {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    (cuntzDeningerE.map p g).comp (cuntzDeningerE.map p f) = cuntzDeningerE.map p (g.comp f) := by
  ext q; obtain ⟨x, rfl⟩ := cuntzDeningerE.mk_surjective p R q
  simp only [AddMonoidHom.comp_apply, cuntzDeningerE.map_mk]
  congr 1; ext i; simp [MvPolynomial.rename_rename]

@[simp, grind =] theorem cuntzDeningerE.map_V {S : Type*} [CommRing S] (f : R →+* S)
    (x : CuntzDeningerE p R) :
    cuntzDeningerE.map p f (cuntzDeningerE.V p R x) =
      cuntzDeningerE.V p S (cuntzDeningerE.map p f x) := by
  obtain ⟨a, rfl⟩ := cuntzDeningerE.mk_surjective p R x
  rw [cuntzDeningerE.V_mk, cuntzDeningerE.map_mk, cuntzDeningerE.map_mk, cuntzDeningerE.V_mk]
  congr 1; exact cuntzDeningerX.map_V _ a

@[simp, grind =] theorem cuntzDeningerE.map_teich {S : Type*} [CommRing S] (f : R →+* S)
    (r : R) :
    cuntzDeningerE.map p f (cuntzDeningerE.teich p R r) = cuntzDeningerE.teich p S (f r) := by
  change cuntzDeningerE.mk p S _ = cuntzDeningerE.mk p S _
  congr 1; rw [cuntzDeningerX.map_teich]; simp

/-- `cuntzDeningerX.map (freePresentation R)` annihilates `cuntzDeningerXI p R`. -/
theorem freePresentation_mem_cuntzDeningerX_zero
    {x : cuntzDeningerX p (MvPolynomial R ℤ)} (hx : x ∈ cuntzDeningerXI p R) :
    cuntzDeningerX.map (freePresentation R) x = 0 := by
  ext i; obtain ⟨g, hg, hagree⟩ := hx (i + 1)
  have h0 : cuntzDeningerX.map (freePresentation R) g = 0 := by
    clear hagree; induction hg using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨n, a, b, hab, rfl⟩; ext j
      have hfa : freePresentation R a = freePresentation R b :=
        sub_eq_zero.mp (by simpa [← map_sub] using (mem_freePresentationKer_iff _).mp hab)
      simp only [map_sub, AddSubgroup.coe_sub, Pi.sub_apply, cuntzDeningerX.coe_map, piMap_apply,
        cuntzDeningerX.coe_iterate_V, cuntzDeningerV_iterate_apply, cuntzDeningerX.coe_teich,
        cuntzDeningerTeich_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
      split_ifs <;> simp [hfa]
    | zero => exact map_zero _
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | neg _ _ ih => rw [map_neg, ih, neg_zero]
  have hgi0 := congrArg (fun z : cuntzDeningerX p R ↦ z.1 i) h0
  simpa [hagree i (Nat.lt_succ_self i)] using hgi0

variable (p R) in
/-- Natural evaluation homomorphism `cuntzDeningerE.toX p R : CuntzDeningerE p R →+
cuntzDeningerX p R`. -/
@[expose] noncomputable def cuntzDeningerE.toX : CuntzDeningerE p R →+ cuntzDeningerX p R :=
  QuotientAddGroup.lift (cuntzDeningerXI p R) (cuntzDeningerX.map (freePresentation R))
    (fun _ hx ↦ freePresentation_mem_cuntzDeningerX_zero hx)

@[simp, grind =] theorem cuntzDeningerE.toX_mk (x : cuntzDeningerX p (MvPolynomial R ℤ)) :
    cuntzDeningerE.toX p R (cuntzDeningerE.mk p R x) =
      cuntzDeningerX.map (freePresentation R) x := rfl

@[simp, grind =] theorem cuntzDeningerE.toX_V (x : CuntzDeningerE p R) :
    cuntzDeningerE.toX p R (cuntzDeningerE.V p R x) =
      cuntzDeningerX.V p R (cuntzDeningerE.toX p R x) := by
  obtain ⟨a, rfl⟩ := cuntzDeningerE.mk_surjective p R x
  exact cuntzDeningerX.map_V (freePresentation R) a

@[simp, grind =] theorem cuntzDeningerE.toX_teich (r : R) :
    cuntzDeningerE.toX p R (cuntzDeningerE.teich p R r) = cuntzDeningerX.teich p R r := by
  change cuntzDeningerX.map (freePresentation R) _ = _
  rw [cuntzDeningerX.map_teich, freePresentation_X]

@[simp, grind =] theorem cuntzDeningerE.toX_map {S : Type*} [CommRing S] (f : R →+* S)
    (x : CuntzDeningerE p R) :
    cuntzDeningerE.toX p S (cuntzDeningerE.map p f x) =
      cuntzDeningerX.map f (cuntzDeningerE.toX p R x) := by
  obtain ⟨a, rfl⟩ := cuntzDeningerE.mk_surjective p R x
  rw [cuntzDeningerE.map_mk, cuntzDeningerE.toX_mk, cuntzDeningerE.toX_mk]
  ext i; simp [freePresentation_comp_rename]

variable (p R) in
/-- **Cuntz–Deninger theorem**: for any prime `p` and commutative ring `R`, `CuntzDeningerE p R`
is canonically isomorphic to `WittVector p R`. -/
@[expose] noncomputable def cuntzDeningerEEquiv [Fact p.Prime] :
    CuntzDeningerE p R ≃+ WittVector p R :=
  let φ : cuntzDeningerX p (MvPolynomial R ℤ) →+ WittVector p R :=
    (WittVector.map (freePresentation R)).toAddMonoidHom.comp
      (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).symm.toAddMonoidHom
  have hker : φ.ker = cuntzDeningerXI p R := by
    rw [cuntzDeningerXI_eq_ghostMap_ker]; ext x; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_map]
    refine ⟨fun hx ↦ ⟨_, hx, (ghostToCuntzDeningerXEquiv p _).apply_symm_apply x⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩; simpa [φ] using hw
  have hsurj : Function.Surjective φ :=
    (WittVector.map_surjective (freePresentation R) (freePresentation_surjective R)).comp
      (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).symm.surjective
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

@[simp, grind =] theorem cuntzDeningerEEquiv_mk [Fact p.Prime]
    (x : cuntzDeningerX p (MvPolynomial R ℤ)) :
    cuntzDeningerEEquiv p R (cuntzDeningerE.mk p R x) =
      WittVector.map (freePresentation R)
        ((ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).symm x) := rfl

@[simp, grind =] theorem cuntzDeningerEEquiv_V [Fact p.Prime] (x : CuntzDeningerE p R) :
    cuntzDeningerEEquiv p R (cuntzDeningerE.V p R x) =
      verschiebung (cuntzDeningerEEquiv p R x) := by
  obtain ⟨a, rfl⟩ := cuntzDeningerE.mk_surjective p R x
  rw [cuntzDeningerE.V_mk, cuntzDeningerEEquiv_mk, cuntzDeningerEEquiv_mk, ← map_verschiebung]
  congr 1; apply (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).injective
  rw [AddEquiv.apply_symm_apply, ghostToCuntzDeningerXEquiv_apply,
    ghostToCuntzDeningerX_verschiebung, ← ghostToCuntzDeningerXEquiv_apply
      (isSMulRegular_mvPolynomial_int p R), AddEquiv.apply_symm_apply]

@[simp, grind =] theorem cuntzDeningerEEquiv_teich [Fact p.Prime] (r : R) :
    cuntzDeningerEEquiv p R (cuntzDeningerE.teich p R r) = teichmuller p r := by
  change cuntzDeningerEEquiv p R (cuntzDeningerE.mk p R _) = _
  rw [cuntzDeningerEEquiv_mk]
  have hteich : (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).symm
      (cuntzDeningerX.teich p (MvPolynomial R ℤ) (MvPolynomial.X r)) =
      teichmuller p (MvPolynomial.X r) := by
    apply (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).injective
    rw [AddEquiv.apply_symm_apply, ghostToCuntzDeningerXEquiv_apply,
      ghostToCuntzDeningerX_teichmuller]
  rw [hteich, map_teichmuller, freePresentation_X]

@[simp, grind =] theorem cuntzDeningerEEquiv_map [Fact p.Prime] {S : Type*} [CommRing S]
    (f : R →+* S) (x : CuntzDeningerE p R) :
    cuntzDeningerEEquiv p S (cuntzDeningerE.map p f x) =
      WittVector.map f (cuntzDeningerEEquiv p R x) := by
  obtain ⟨a, rfl⟩ := cuntzDeningerE.mk_surjective p R x
  rw [cuntzDeningerE.map_mk, cuntzDeningerEEquiv_mk, cuntzDeningerEEquiv_mk]
  have hcomm : (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p S)).symm
      (cuntzDeningerX.map (MvPolynomial.rename f).toRingHom a) =
      WittVector.map (MvPolynomial.rename f).toRingHom
        ((ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p R)).symm a) := by
    apply (ghostToCuntzDeningerXEquiv p (isSMulRegular_mvPolynomial_int p S)).injective
    rw [AddEquiv.apply_symm_apply, ghostToCuntzDeningerXEquiv_apply, ghostToCuntzDeningerX_map,
      ← ghostToCuntzDeningerXEquiv_apply (isSMulRegular_mvPolynomial_int p R),
      AddEquiv.apply_symm_apply]
  rw [hcomm]; ext i; simp [freePresentation_comp_rename]

@[simp, grind =] theorem ghostToCuntzDeningerX_cuntzDeningerEEquiv [Fact p.Prime]
    (x : CuntzDeningerE p R) :
    ghostToCuntzDeningerX p R (cuntzDeningerEEquiv p R x) = cuntzDeningerE.toX p R x := by
  obtain ⟨a, rfl⟩ := cuntzDeningerE.mk_surjective p R x
  rw [cuntzDeningerEEquiv_mk, ghostToCuntzDeningerX_map, cuntzDeningerE.toX_mk,
    ← ghostToCuntzDeningerXEquiv_apply (isSMulRegular_mvPolynomial_int p R),
    AddEquiv.apply_symm_apply]

variable (p) in
/-- When `(p : R)` is regular on `R`, `cuntzDeningerE.toX p R` promotes to an isomorphism
`CuntzDeningerE p R ≃+ cuntzDeningerX p R`. -/
@[expose] noncomputable def cuntzDeningerEToXEquiv [Fact p.Prime]
    (hreg : IsSMulRegular R (p : R)) : CuntzDeningerE p R ≃+ cuntzDeningerX p R :=
  (cuntzDeningerEEquiv p R).trans (ghostToCuntzDeningerXEquiv p hreg)

@[simp, grind =] theorem cuntzDeningerEToXEquiv_apply [Fact p.Prime]
    (hreg : IsSMulRegular R (p : R)) (x : CuntzDeningerE p R) :
    cuntzDeningerEToXEquiv p hreg x = cuntzDeningerE.toX p R x := by
  simp [cuntzDeningerEToXEquiv]

/-- Multiplication by `p` on `CuntzDeningerE p R` is injective whenever `(p : R)` is regular on
`R`. -/
theorem isSMulRegular_cuntzDeningerE [Fact p.Prime] (hreg : IsSMulRegular R (p : R)) :
    IsSMulRegular (CuntzDeningerE p R) p := by
  intro x y hxy; apply (cuntzDeningerEEquiv p R).injective
  apply ghostMap_injective_of_isSMulRegular hreg; ext n
  have h1 := congrArg (fun z : CuntzDeningerE p R ↦
    ghostComponent n (cuntzDeningerEEquiv p R z)) hxy
  simp only [map_nsmul, ghostMap_apply] at h1 ⊢
  exact hreg (by simpa only [smul_eq_mul, nsmul_eq_mul] using h1)

private theorem cuntzDeningerEEquiv_iterate_V [Fact p.Prime] (k : ℕ) (z : CuntzDeningerE p R) :
    cuntzDeningerEEquiv p R (iterateAddHom (cuntzDeningerE.V p R) k z) =
      verschiebung^[k] (cuntzDeningerEEquiv p R z) := by
  rw [iterateAddHom_apply]; induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cuntzDeningerEEquiv_V, ih]

/-- Hausdorffness of `CuntzDeningerE p R` for the `V`-filtration. -/
theorem isHausdorff_cuntzDeningerE [Fact p.Prime] (x : CuntzDeningerE p R)
    (hx : ∀ n : ℕ, x ∈ (iterateAddHom (cuntzDeningerE.V p R) n).range) : x = 0 := by
  apply (cuntzDeningerEEquiv p R).injective; rw [map_zero]; ext i; rw [zero_coeff]
  obtain ⟨y, hy⟩ := hx (i + 1); rw [← hy, cuntzDeningerEEquiv_iterate_V]
  exact iterate_verschiebung_coeff_eq_zero _ (Nat.lt_succ_self i)

/-- Sequential Cauchy precompleteness of `CuntzDeningerE p R` for the `V`-filtration. -/
theorem isPrecomplete_cuntzDeningerE [Fact p.Prime] (f : ℕ → CuntzDeningerE p R)
    (hf : ∀ {m n : ℕ},
      m ≤ n → f n - f m ∈ (iterateAddHom (cuntzDeningerE.V p R) m).range) :
    ∃ L : CuntzDeningerE p R, ∀ n : ℕ,
      L - f n ∈ (iterateAddHom (cuntzDeningerE.V p R) n).range := by
  have hstab : ∀ {i m n : ℕ}, i < m → m ≤ n →
      (cuntzDeningerEEquiv p R (f n)).coeff i = (cuntzDeningerEEquiv p R (f m)).coeff i := by
    intro i m n him hmn
    refine le_coeff_eq_iff_le_sub_coeff_eq_zero.mpr (fun j hj ↦ ?_) i him
    obtain ⟨u, hu⟩ := hf hmn
    have hu' := congrArg (cuntzDeningerEEquiv p R) hu
    rw [map_sub] at hu'; rw [← hu', cuntzDeningerEEquiv_iterate_V]
    exact iterate_verschiebung_coeff_eq_zero _ hj
  let wL : WittVector p R := mk p fun i ↦ (cuntzDeningerEEquiv p R (f (i + 1))).coeff i
  refine ⟨(cuntzDeningerEEquiv p R).symm wL, fun n ↦ ?_⟩
  have hdiff : ∀ i < n, (wL - cuntzDeningerEEquiv p R (f n)).coeff i = 0 :=
    le_coeff_eq_iff_le_sub_coeff_eq_zero.mp fun i hi ↦ by
      rw [coeff_mk]; exact (hstab (Nat.lt_succ_self i) hi).symm
  refine ⟨(cuntzDeningerEEquiv p R).symm ((wL - cuntzDeningerEEquiv p R (f n)).shift n), ?_⟩
  apply (cuntzDeningerEEquiv p R).injective
  rw [cuntzDeningerEEquiv_iterate_V, AddEquiv.apply_symm_apply, map_sub, AddEquiv.apply_symm_apply]
  exact (eq_iterate_verschiebung hdiff).symm

/-- Every element of `CuntzDeningerE p R` is topologically generated by finite sums of
`V^n ⟨r⟩` modulo the `V`-filtration. -/
theorem cuntzDeningerE_topologically_generated [Fact p.Prime] (x : CuntzDeningerE p R) (N : ℕ) :
    ∃ y ∈ AddSubgroup.closure
        {z : CuntzDeningerE p R | ∃ (n : ℕ) (r : R),
          z = (cuntzDeningerE.V p R)^[n] (cuntzDeningerE.teich p R r)},
      x - y ∈ (iterateAddHom (cuntzDeningerE.V p R) N).range := by
  let w := cuntzDeningerEEquiv p R x; let a : ℕ → R := fun i ↦ (teichTail w i).coeff 0
  have hinter : ∀ (n : ℕ) (r : R),
      (cuntzDeningerEEquiv p R).symm (verschiebung^[n] (teichmuller p r)) =
        (cuntzDeningerE.V p R)^[n] (cuntzDeningerE.teich p R r) := fun n r ↦ by
    apply (cuntzDeningerEEquiv p R).injective; rw [AddEquiv.apply_symm_apply]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cuntzDeningerEEquiv_V, ih]
  have hpow : (cuntzDeningerEEquiv p R).symm (verschiebung^[N] (teichTail w N)) =
      iterateAddHom (cuntzDeningerE.V p R) N ((cuntzDeningerEEquiv p R).symm (teichTail w N)) := by
    apply (cuntzDeningerEEquiv p R).injective
    rw [AddEquiv.apply_symm_apply, cuntzDeningerEEquiv_iterate_V, AddEquiv.apply_symm_apply]
  let y : CuntzDeningerE p R :=
    ∑ i ∈ Finset.range N, (cuntzDeningerE.V p R)^[i] (cuntzDeningerE.teich p R (a i))
  refine ⟨y, sum_mem fun i _ ↦ AddSubgroup.subset_closure ⟨i, a i, rfl⟩,
    (cuntzDeningerEEquiv p R).symm (teichTail w N), ?_⟩
  have hx := congrArg (cuntzDeningerEEquiv p R).symm (eq_sum_teichTail w N)
  rw [(cuntzDeningerEEquiv p R).symm_apply_apply, map_add, map_sum, hpow] at hx
  have hsum : (∑ i ∈ Finset.range N, (cuntzDeningerEEquiv p R).symm
      (verschiebung^[i] (teichmuller p (a i)))) = y :=
    Finset.sum_congr rfl fun i _ ↦ hinter i (a i)
  rw [hsum] at hx; rw [hx, add_sub_cancel_left]

/-! ### 5. Nontrivial Witnesses over `ℤ` and `ZMod p` -/

private theorem isSMulRegular_int (p : ℕ) [hp : Fact p.Prime] : IsSMulRegular ℤ (p : ℤ) :=
  fun _ _ h ↦ mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
    (by simpa only [smul_eq_mul] using h)

/-- `[Nontrivial]` positive witness: over `ℤ`, `WittVector p ℤ ≃+ cuntzDeningerX p ℤ`. -/
@[expose] noncomputable def ghostToCuntzDeningerXEquivInt (p : ℕ) [hp : Fact p.Prime] :
    WittVector p ℤ ≃+ cuntzDeningerX p ℤ :=
  ghostToCuntzDeningerXEquiv p fun _ _ h ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero)
      (by simpa only [smul_eq_mul] using h)

/-- `[Nontrivial]` positive witness: multiplication by `p` is injective on
`CuntzDeningerE p ℤ`. -/
theorem isSMulRegular_cuntzDeningerE_int (p : ℕ) [Fact p.Prime] :
    IsSMulRegular (CuntzDeningerE p ℤ) p :=
  isSMulRegular_cuntzDeningerE (isSMulRegular_int p)

/-- `[Nontrivial]` negative witness: over `ZMod p`, the nonzero element
`cuntzDeningerE.V p (ZMod p) (cuntzDeningerE.teich p (ZMod p) 1)` lies in the kernel of
`cuntzDeningerE.toX p (ZMod p)`. -/
theorem exists_ne_zero_mem_ker_cuntzDeningerE_toX_zmod (p : ℕ) [Fact p.Prime] :
    ∃ x : CuntzDeningerE p (ZMod p), x ≠ 0 ∧ x ∈ (cuntzDeningerE.toX p (ZMod p)).ker := by
  refine ⟨cuntzDeningerE.V p (ZMod p) (cuntzDeningerE.teich p (ZMod p) 1), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun z : CuntzDeningerE p (ZMod p) ↦
      (cuntzDeningerEEquiv p (ZMod p) z).coeff 1) h
    simp only [cuntzDeningerEEquiv_V, cuntzDeningerEEquiv_teich, verschiebung_coeff_succ,
      teichmuller_coeff_zero, map_zero, zero_coeff] at h1
    exact one_ne_zero h1
  · rw [AddMonoidHom.mem_ker]; ext i; rcases i with _ | i
    · simp
    · simp only [cuntzDeningerE.toX_V, cuntzDeningerE.toX_teich, cuntzDeningerX.coe_V,
        cuntzDeningerV_succ, cuntzDeningerX.coe_teich, cuntzDeningerTeich_apply,
        ZMod.natCast_self, zero_mul, ZeroMemClass.coe_zero, Pi.zero_apply]

end Presentation

end WittVector
