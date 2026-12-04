module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AlcoveFacet
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Coxeter.ExchangeCondition
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Wall

/-!
# The Affine Coxeter System on `P.affineWeylGroup`

Establishes the Coxeter presentation of `P.affineWeylGroup` for a finite reduced crystallographic
irreducible root pairing `P` over an Archimedean ordered field `R` with base `b`:

1. **Affine roots and coreflections**: `affRootNeg`, `affRootAct`, and conjugation of
   `P.affineCoreflection` by elements of `P.extendedAffineWeylGroup`.
2. **Hyperplane separation**: `affineSepSet P b y` and `alcoveLength P b f`, with the
   wall-crossing formula `ncard_affineSepSet_wallReflection` and inversion invariance
   `alcoveLength_inv_of_mem_extendedAffineWeylGroup`.
3. **Gallery lemma and Coxeter system**: `exists_word_eraseIdx_of_sep`, the Coxeter system
   `affineCoxeterSystem P b` via `CoxeterSystem.ofExchange`, length identification
   `length_affineCoxeterSystem`, reflection characterization
   `isReflection_affineCoxeterSystem_iff`, and Bruhat step iff hyperplane separation
   `bruhatStep_affineCoreflection_mul_iff`.
-/

public section

open TauCeti

namespace RootPairing.AffineCoxeter

/-! ### Affine Root Labels and Extended Affine Action -/

section AffineRootLabels

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- Negation of an affine root label `(j, k) ↦ (-j, -k)`. -/
noncomputable def affRootNeg (p : ι × ℤ) : ι × ℤ :=
  (P.reflectionPerm p.1 p.1, -p.2)

@[simp]
theorem affRootNeg_invol (p : ι × ℤ) : affRootNeg P (affRootNeg P p) = p := by
  obtain ⟨j, k⟩ := p
  simp [affRootNeg]

theorem affRootNeg_injective : Function.Injective (affRootNeg P) :=
  Function.LeftInverse.injective (affRootNeg_invol P)

theorem root'_affRootNeg_sub (p : ι × ℤ) (x : N) :
    P.root' (affRootNeg P p).1 x - ((affRootNeg P p).2 : R) = -(P.root' p.1 x - (p.2 : R)) := by
  simp only [affRootNeg, RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]
  ring

theorem affineCoreflection_reflectionPerm_self (j : ι) (k : ℤ) :
    P.affineCoreflection (P.reflectionPerm j j) (-k : ℤ) = P.affineCoreflection j k := by
  ext x
  simp only [RootPairing.affineCoreflection_apply_eq_sub, RootPairing.root'_reflectionPerm_self,
    LinearMap.neg_apply, Int.cast_neg, P.coroot_reflectionPerm, P.coreflection_apply_self,
    smul_neg, sub_neg_eq_add]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Action of the affine reflection `s_{j₀, c}` on affine root labels `(j, k)`. -/
noncomputable def affWallPerm [P.IsCrystallographic] (j₀ : ι) (c : ℤ) (p : ι × ℤ) :
    ι × ℤ :=
  (P.reflectionPerm j₀ p.1, p.2 - P.pairingIn ℤ p.1 j₀ * c)

@[simp]
theorem affWallPerm_invol [CharZero R] [P.IsCrystallographic] (j₀ : ι) (c : ℤ)
    (p : ι × ℤ) :
    affWallPerm P j₀ c (affWallPerm P j₀ c p) = p := by
  obtain ⟨j, k⟩ := p
  simp only [affWallPerm, RootPairing.reflectionPerm_self, Prod.mk.injEq, true_and]
  have hpair : P.pairingIn ℤ (P.reflectionPerm j₀ j) j₀ = -P.pairingIn ℤ j j₀ := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    rw [map_neg, RootPairing.algebraMap_pairingIn, RootPairing.algebraMap_pairingIn,
      ← P.root_coroot'_eq_pairing, P.root_reflectionPerm, RootPairing.coroot'_reflection_self,
      P.root_coroot'_eq_pairing]
  rw [hpair]; ring

theorem affWallPerm_injective [CharZero R] [P.IsCrystallographic] (j₀ : ι) (c : ℤ) :
    Function.Injective (affWallPerm P j₀ c) :=
  Function.LeftInverse.injective (affWallPerm_invol P j₀ c)

theorem affWallPerm_wall [CharZero R] [P.IsCrystallographic] (j₀ : ι) (c : ℤ) :
    affWallPerm P j₀ c (j₀, c) = (P.reflectionPerm j₀ j₀, -c) := by
  simp only [affWallPerm, RootPairing.pairingIn_same, Prod.mk.injEq, true_and]; ring

theorem affWallPerm_wall' [CharZero R] [P.IsCrystallographic] (j₀ : ι) (c : ℤ) :
    affWallPerm P j₀ c (P.reflectionPerm j₀ j₀, -c) = (j₀, c) := by
  simpa [affWallPerm_wall] using affWallPerm_invol P j₀ c (j₀, c)

/-- An element `f ∈ P.extendedAffineWeylGroup` acts on affine root labels `(j, k)` preserving the
evaluation `α_j(x) - k` and conjugating `P.affineCoreflection j k`. -/
theorem exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup {f : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) (p : ι × ℤ) :
    ∃ q : ι × ℤ,
      (∀ z : N, P.root' q.1 (f z) - (q.2 : R) = P.root' p.1 z - (p.2 : R)) ∧
      f * P.affineCoreflection p.1 p.2 * f⁻¹ = P.affineCoreflection q.1 q.2 := by
  obtain ⟨j, k⟩ := p
  have hf' := P.mem_extendedAffineWeylGroup_iff.mp hf
  obtain ⟨π, hπroot, hπcoroot⟩ :=
    P.exists_root'_apply_eq_and_apply_coroot_eq_of_mem_closure_range_coreflection (inv_mem hf'.1)
  have hcor : f.linear (P.coroot j) = P.coroot (π j) := by
    have h1 := congrArg f.linear (hπcoroot j)
    rw [← mul_apply_eq_comp, mul_inv_cancel] at h1
    simpa using h1.symm
  have hlin_inv : ∀ v : N, P.root' j (f.linear.symm v) = P.root' (π j) v := fun v => hπroot j v
  obtain ⟨m, hm⟩ := P.mem_coweightLattice.mp hf'.2 (π j)
  refine ⟨(π j, k + m), fun z => ?_, ?_⟩
  · have hlin : P.root' (π j) (f.linear z) = P.root' j z := by
      have := hlin_inv (f.linear z)
      simpa using this.symm
    rw [AffineEquiv.apply_eq_linear_add, map_add, hlin, hm, Int.cast_add]
    ring
  · ext x
    have hinv_eq : f⁻¹ x = f.linear.symm (x - f 0) := by
      apply f.injective
      conv_rhs => rw [AffineEquiv.apply_eq_linear_add, LinearEquiv.apply_symm_apply, sub_add_cancel]
      exact f.apply_symm_apply x
    have hr : P.root' j (f⁻¹ x) = P.root' (π j) x - (m : R) := by
      rw [hinv_eq, hlin_inv, map_sub, hm]
    change f (P.affineCoreflection j k (f⁻¹ x)) = P.affineCoreflection (π j) (k + m : ℤ) x
    rw [P.affineCoreflection_apply_eq_sub, P.affineCoreflection_apply_eq_sub]
    have hmap : ∀ (y v : N) (c : R), f (y - c • v) = f y - c • f.linear v := by
      intro y v c
      conv_lhs => rw [AffineEquiv.apply_eq_linear_add]
      conv_rhs => rw [AffineEquiv.apply_eq_linear_add]
      rw [map_sub, map_smul]
      abel
    rw [hmap, show f (f⁻¹ x) = x from f.apply_symm_apply x, hr, hcor, Int.cast_add]
    congr 1; congr 1; ring

theorem affRoot_eq_of_forall_sub_eq [CharZero R] {p q : ι × ℤ}
    (h : ∀ z : N, P.root' p.1 z - (p.2 : R) = P.root' q.1 z - (q.2 : R)) : p = q := by
  have hk : p.2 = q.2 := by
    have h0 := h 0
    simp only [map_zero, zero_sub, neg_inj] at h0
    exact_mod_cast h0
  have hroot : P.root' p.1 = P.root' q.1 := LinearMap.ext fun z => by
    have hz := h z
    rw [hk] at hz
    exact sub_left_inj.mp hz
  have hj : p.1 = q.1 := P.root.injective (P.toPerfPair.injective hroot)
  exact Prod.ext hj hk

/-- Induced bijection on affine root labels `ι × ℤ` associated to `f ∈ P.extendedAffineWeylGroup`.
-/
noncomputable def affRootAct [CharZero R] {f : N ≃ᵃ[R] N} (hf : f ∈ P.extendedAffineWeylGroup) :
    ι × ℤ ≃ ι × ℤ where
  toFun p := (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P hf p).choose
  invFun p :=
    (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P (inv_mem hf) p).choose
  left_inv p := by
    apply affRoot_eq_of_forall_sub_eq P
    intro z
    set q := (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P hf p).choose
    have h1 := (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P (inv_mem hf)
      q).choose_spec.1 (f z)
    have h2 :=
      (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P hf p).choose_spec.1 z
    simpa [AffineEquiv.inv_def] using h1.trans h2
  right_inv p := by
    apply affRoot_eq_of_forall_sub_eq P
    intro z
    set q :=
      (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P (inv_mem hf) p).choose
    have h1 := (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P hf
      q).choose_spec.1 (f⁻¹ z)
    have h2 := (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P (inv_mem hf)
      p).choose_spec.1 z
    simpa [AffineEquiv.inv_def] using h1.trans h2

theorem root'_affRootAct_sub [CharZero R] {f : N ≃ᵃ[R] N} (hf : f ∈ P.extendedAffineWeylGroup)
    (p : ι × ℤ) (z : N) :
    P.root' (affRootAct P hf p).1 (f z) - ((affRootAct P hf p).2 : R) =
      P.root' p.1 z - (p.2 : R) :=
  (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P hf p).choose_spec.1 z

theorem conj_affineCoreflection_eq_affRootAct [CharZero R] {f : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) (p : ι × ℤ) :
    f * P.affineCoreflection p.1 p.2 * f⁻¹ =
      P.affineCoreflection (affRootAct P hf p).1 (affRootAct P hf p).2 :=
  (exists_conj_affineCoreflection_of_mem_extendedAffineWeylGroup P hf p).choose_spec.2

@[simp]
theorem affRootAct_one [CharZero R] (p : ι × ℤ) :
    affRootAct P (one_mem P.extendedAffineWeylGroup) p = p := by
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  simpa using root'_affRootAct_sub P (one_mem P.extendedAffineWeylGroup) p z

theorem affRootAct_mul [CharZero R] {f g : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) (hg : g ∈ P.extendedAffineWeylGroup) (p : ι × ℤ) :
    affRootAct P (mul_mem hf hg) p = affRootAct P hf (affRootAct P hg p) := by
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  have h1 := root'_affRootAct_sub P (mul_mem hf hg) p (g⁻¹ (f⁻¹ z))
  have h2 := root'_affRootAct_sub P hf (affRootAct P hg p) (f⁻¹ z)
  have h3 := root'_affRootAct_sub P hg p (g⁻¹ (f⁻¹ z))
  have hfg : (f * g) (g⁻¹ (f⁻¹ z)) = z := by
    change f (g (g⁻¹ (f⁻¹ z))) = z
    simp [AffineEquiv.inv_def]
  have hf' : f (f⁻¹ z) = z := f.apply_symm_apply z
  have hg' : g (g⁻¹ (f⁻¹ z)) = f⁻¹ z := g.apply_symm_apply (f⁻¹ z)
  rw [hfg] at h1
  rw [hf'] at h2
  rw [hg'] at h3
  exact h1.trans (h2.trans h3).symm

theorem affRootAct_symm_eq_inv [CharZero R] {f : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) (p : ι × ℤ) :
    (affRootAct P hf).symm p = affRootAct P (inv_mem hf) p := (rfl)

theorem affRootAct_affineCoreflection [CharZero R] [P.IsCrystallographic] (j₀ : ι) (c : ℤ)
    (p : ι × ℤ) :
    affRootAct P (P.affineWeylGroup_le_extendedAffineWeylGroup
      (P.affineCoreflection_mem_affineWeylGroup j₀ c)) p = affWallPerm P j₀ c p := by
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  have h1 := root'_affRootAct_sub P (P.affineWeylGroup_le_extendedAffineWeylGroup
    (P.affineCoreflection_mem_affineWeylGroup j₀ c)) p (P.affineCoreflection j₀ c z)
  have hinv : P.affineCoreflection j₀ c (P.affineCoreflection j₀ c z) = z := by
    change (P.affineCoreflection j₀ c * P.affineCoreflection j₀ c) z = z
    rw [P.affineCoreflection_mul_self]; rfl
  rw [hinv] at h1
  have hr : P.root' (P.reflectionPerm j₀ p.1) z =
      P.root' p.1 z - P.pairing p.1 j₀ * P.root' j₀ z := by
    change P.toPerfPair (P.root (P.reflectionPerm j₀ p.1)) z = _
    rw [P.root_reflectionPerm, P.reflection_apply, map_sub, map_smul]
    rfl
  have hp : ((P.pairingIn ℤ p.1 j₀ : ℤ) : R) = P.pairing p.1 j₀ := P.algebraMap_pairingIn ℤ p.1 j₀
  rw [h1, P.affineCoreflection_apply_eq_sub, map_sub, map_smul, P.root'_coroot_eq_pairing,
    affWallPerm, hr, smul_eq_mul, Int.cast_sub, Int.cast_mul, hp]
  ring

end AffineRootLabels

/-! ### Wall Separation and Alcove Length -/

section AffineSeparation

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]

/-- Positivity of the affine root `α_j - k` on the fundamental alcove `A`. -/
def IsAffineRootPos (p : ι × ℤ) : Prop :=
  p.2 < 0 ∨ (p.2 = 0 ∧ 0 < b.height p.1)

omit [Finite ι] [Nonempty ι] in
theorem isAffineRootPos_iff (p : ι × ℤ) :
    IsAffineRootPos P b p ↔ p.2 < 0 ∨ (p.2 = 0 ∧ 0 < b.height p.1) := Iff.rfl

/-- The set of positive affine roots whose hyperplane separates `x` from `A`. -/
def affineSepSet (x : N) : Set (ι × ℤ) :=
  {p | IsAffineRootPos P b p ∧ P.root' p.1 x < p.2}

omit [Nonempty ι] in
theorem affineSepSet_finite [Archimedean R] (x : N) : (affineSepSet P b x).Finite := by
  choose n hn using fun j => exists_int_lt (P.root' j x)
  refine (Set.finite_iUnion fun j =>
    (Set.finite_singleton j).prod (Set.finite_Icc (n j) 0)).subset ?_
  rintro ⟨j, k⟩ ⟨hpos, hk⟩
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_prod.mpr ⟨rfl, ?_, ?_⟩⟩
  · exact (Int.cast_lt.mp ((hn j).trans hk)).le
  · rcases hpos with h | h
    · exact h.le
    · exact h.1.le

omit [Finite ι] [Nonempty ι] in
/-- Every pair `(j, k)` has a unique sign choice that is positive on `A`. -/
theorem isAffineRootPos_xor_neg [P.IsCrystallographic] (j : ι) (k : ℤ) :
    (IsAffineRootPos P b (j, k) ∧ ¬IsAffineRootPos P b (P.reflectionPerm j j, -k)) ∨
      (¬IsAffineRootPos P b (j, k) ∧ IsAffineRootPos P b (P.reflectionPerm j j, -k)) := by
  have hh : b.height (P.reflectionPerm j j) = -b.height j := by
    rw [b.height_reflectionPerm, P.pairingIn_same]; ring
  have hne : b.height j ≠ 0 := b.height_ne_zero j
  simp only [IsAffineRootPos]
  omega

/-- The unique positive affine root `(j, k)` attached to a wall node `a : Option b.support`. -/
noncomputable def wallPosRoot : Option b.support → ι × ℤ
  | none => (P.reflectionPerm b.highestRoot b.highestRoot, -1)
  | some i => (i.1, 0)

@[simp]
theorem wallPosRoot_none :
    wallPosRoot P b none = (P.reflectionPerm b.highestRoot b.highestRoot, -1) := (rfl)

@[simp]
theorem wallPosRoot_some (i : b.support) : wallPosRoot P b (some i) = (i.1, 0) := (rfl)

theorem isAffineRootPos_wallPosRoot (a : Option b.support) :
    IsAffineRootPos P b (wallPosRoot P b a) := by
  rcases a with _ | i
  · exact Or.inl (by simp [wallPosRoot])
  · exact Or.inr ⟨rfl, (RootPairing.Base.isPos_iff b).mp (b.isPos_of_mem_support i.2)⟩

/-- Pair `(j₀, c)` defining `b.affineWallReflection a = P.affineCoreflection j₀ c`. -/
noncomputable def wallParam : Option b.support → ι × ℤ
  | none => (b.highestRoot, 1)
  | some i => (i.1, 0)

@[simp]
theorem wallParam_none : wallParam P b none = (b.highestRoot, 1) := (rfl)

@[simp]
theorem wallParam_some (i : b.support) : wallParam P b (some i) = (i.1, 0) := (rfl)

theorem affineWallReflection_eq_wallParam (a : Option b.support) :
    b.affineWallReflection a = P.affineCoreflection (wallParam P b a).1 (wallParam P b a).2 := by
  rcases a with _ | i
  · simp [wallParam]
  · simp [wallParam]

theorem affineCoreflection_wallPosRoot (a : Option b.support) :
    P.affineCoreflection (wallPosRoot P b a).1 (wallPosRoot P b a).2 =
      b.affineWallReflection a := by
  rcases a with _ | i
  · rw [b.affineWallReflection_none]
    simpa [wallPosRoot] using affineCoreflection_reflectionPerm_self P b.highestRoot 1
  · simp [wallPosRoot]

private theorem wallPosRoot_eq_wallParam_or_neg (a : Option b.support) :
    wallPosRoot P b a = wallParam P b a ∨
      wallPosRoot P b a =
        (P.reflectionPerm (wallParam P b a).1 (wallParam P b a).1, -(wallParam P b a).2) := by
  rcases a with _ | i
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The affine wall reflection `s_a` as an element of `P.affineWeylGroup`. -/
noncomputable def affineSimpleRefl (a : Option b.support) : P.affineWeylGroup :=
  ⟨b.affineWallReflection a, b.affineWallReflection_mem_affineWeylGroup a⟩

@[simp]
theorem coe_affineSimpleRefl (a : Option b.support) :
    (affineSimpleRefl P b a : N ≃ᵃ[R] N) = b.affineWallReflection a := (rfl)

@[simp]
theorem affineSimpleRefl_mul_self (a : Option b.support) :
    affineSimpleRefl P b a * affineSimpleRefl P b a = 1 :=
  Subtype.ext (b.affineWallReflection_mul_self a)

@[simp]
theorem inv_affineSimpleRefl (a : Option b.support) :
    (affineSimpleRefl P b a)⁻¹ = affineSimpleRefl P b a :=
  Subtype.ext (b.inv_affineWallReflection a)

/-- Canonical basepoint in the open fundamental alcove `A`. -/
noncomputable def alcoveBasepoint : N :=
  (RootPairing.fundamentalAlcove_nonempty b).choose

theorem alcoveBasepoint_mem :
    alcoveBasepoint P b ∈ RootPairing.fundamentalAlcove P b :=
  (RootPairing.fundamentalAlcove_nonempty b).choose_spec

theorem alcoveBasepoint_regular [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (j : ι) (k : ℤ) : P.root' j (alcoveBasepoint P b) ≠ k :=
  RootPairing.root'_ne_intCast_of_mem_fundamentalAlcove (alcoveBasepoint_mem P b) j k

/-- Positivity of an affine root on `A` is equivalent to positivity at `alcoveBasepoint P b`. -/
theorem isAffineRootPos_iff_lt_alcoveBasepoint [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (p : ι × ℤ) :
    IsAffineRootPos P b p ↔ (p.2 : R) < P.root' p.1 (alcoveBasepoint P b) := by
  obtain ⟨j, k⟩ := p
  have hx₀ := alcoveBasepoint_mem P b
  have hlo := RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ j
  have hhi := RootPairing.root'_lt_one_of_mem_fundamentalAlcove hx₀ j
  simp only [IsAffineRootPos]
  constructor
  · rintro (hk | ⟨rfl, hj⟩)
    · have hk' : (k : R) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      linarith
    · simpa using (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀ j
        ((RootPairing.Base.isPos_iff b).mpr hj)).1
  · intro hlt
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · exact Or.inl hk
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hnot
      have hht : b.height (P.reflectionPerm j j) = -b.height j := by
        rw [b.height_reflectionPerm, P.pairingIn_same]; ring
      have hneg := (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀
        (P.reflectionPerm j j) (by
          rw [RootPairing.Base.isPos_iff, hht]
          have hne := b.height_ne_zero j
          omega)).1
      simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply] at hneg
      simp only [Int.cast_zero] at hlt
      linarith
    · have hk' : (1 : R) ≤ k := by exact_mod_cast hk
      linarith

theorem mem_affineSepSet_iff_lt_lt [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (y : N) (p : ι × ℤ) :
    p ∈ affineSepSet P b y ↔
      (p.2 : R) < P.root' p.1 (alcoveBasepoint P b) ∧ P.root' p.1 y < (p.2 : R) := by
  simp only [affineSepSet, Set.mem_ofPred_eq, isAffineRootPos_iff_lt_alcoveBasepoint]

theorem affineSepSet_alcoveBasepoint [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] :
    affineSepSet P b (alcoveBasepoint P b) = ∅ := by
  ext p
  simp only [mem_affineSepSet_iff_lt_lt, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact le_of_lt

theorem mem_affineSepSet_wallPosRoot_iff (y : N) (a : Option b.support) :
    wallPosRoot P b a ∈ affineSepSet P b y ↔ b.affineSimpleRoot a y < 0 := by
  simp only [affineSepSet, Set.mem_ofPred_eq, isAffineRootPos_wallPosRoot, true_and]
  rcases a with _ | i
  · simp only [wallPosRoot, RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply,
      Int.cast_neg, Int.cast_one, RootPairing.Base.affineSimpleRoot_none]
    constructor <;> intro h <;> linarith
  · simp [wallPosRoot, RootPairing.Base.affineSimpleRoot_some]

/-- Product of a word of affine wall reflections in `P.affineWeylGroup`. -/
noncomputable def affineWordProd (ω : List (Option b.support)) : P.affineWeylGroup :=
  (ω.map (affineSimpleRefl P b)).prod

@[simp]
theorem affineWordProd_nil : affineWordProd P b [] = 1 := (rfl)

@[simp]
theorem affineWordProd_cons (a : Option b.support) (ω : List (Option b.support)) :
    affineWordProd P b (a :: ω) = affineSimpleRefl P b a * affineWordProd P b ω := (rfl)

@[simp]
theorem affineWordProd_append (ω₁ ω₂ : List (Option b.support)) :
    affineWordProd P b (ω₁ ++ ω₂) = affineWordProd P b ω₁ * affineWordProd P b ω₂ := by
  simp [affineWordProd]

/-- Wall-separation length function on `N ≃ᵃ[R] N`. -/
noncomputable def alcoveLength (f : N ≃ᵃ[R] N) : ℕ :=
  (affineSepSet P b (f (alcoveBasepoint P b))).ncard

theorem alcoveLength_def (f : N ≃ᵃ[R] N) :
    alcoveLength P b f = (affineSepSet P b (f (alcoveBasepoint P b))).ncard := (rfl)

@[simp]
theorem alcoveLength_one [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] :
    alcoveLength P b 1 = 0 := by
  simp [alcoveLength, affineSepSet_alcoveBasepoint]

/-- Wall-separation length is invariant under inversion on `P.extendedAffineWeylGroup`. -/
theorem alcoveLength_inv_of_mem_extendedAffineWeylGroup [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] {f : N ≃ᵃ[R] N} (hf : f ∈ P.extendedAffineWeylGroup) :
    alcoveLength P b f⁻¹ = alcoveLength P b f := by
  let e : ι × ℤ → ι × ℤ := fun p => affRootNeg P (affRootAct P hf p)
  have he_inj : Function.Injective e := (affRootNeg_injective P).comp (affRootAct P hf).injective
  have himg : e '' affineSepSet P b (f⁻¹ (alcoveBasepoint P b)) =
      affineSepSet P b (f (alcoveBasepoint P b)) := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_affineSepSet_iff_lt_lt] at hp ⊢
      rw [AffineEquiv.inv_def] at hp
      dsimp only [e]
      have h1 := root'_affRootAct_sub P hf p (alcoveBasepoint P b)
      have h2 := root'_affRootAct_sub P hf p (f⁻¹ (alcoveBasepoint P b))
      simp only [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at h2
      have hn1 := root'_affRootNeg_sub P (affRootAct P hf p) (alcoveBasepoint P b)
      have hn2 := root'_affRootNeg_sub P (affRootAct P hf p) (f (alcoveBasepoint P b))
      constructor <;> linarith
    · intro hr
      refine ⟨(affRootAct P hf).symm (affRootNeg P r), ?_, by simp [e]⟩
      rw [mem_affineSepSet_iff_lt_lt] at hr ⊢
      rw [AffineEquiv.inv_def]
      set p := (affRootAct P hf).symm (affRootNeg P r)
      have hact : affRootAct P hf p = affRootNeg P r := (affRootAct P hf).apply_symm_apply _
      have h1 := root'_affRootAct_sub P hf p (alcoveBasepoint P b)
      have h2 := root'_affRootAct_sub P hf p (f⁻¹ (alcoveBasepoint P b))
      simp only [hact, AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at h1 h2
      have hn1 := root'_affRootNeg_sub P r (alcoveBasepoint P b)
      have hn2 := root'_affRootNeg_sub P r (f (alcoveBasepoint P b))
      constructor <;> linarith
  simp only [alcoveLength, ← himg, Set.ncard_image_of_injective _ he_inj]

end AffineSeparation

/-! ### Wall Crossing, Gallery Lemma, and the Affine Coxeter System -/

section AffineCoxeter

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

omit [Archimedean R] in
/-- Reflecting across wall `a` preserves positivity of every affine root except the two opposite
roots on wall `a`. -/
theorem isAffineRootPos_affWallPerm_wallParam (a : Option b.support) {p : ι × ℤ}
    (hp₁ : p ≠ wallParam P b a)
    (hp₂ : p ≠ (P.reflectionPerm (wallParam P b a).1 (wallParam P b a).1, -(wallParam P b a).2)) :
    IsAffineRootPos P b (affWallPerm P (wallParam P b a).1 (wallParam P b a).2 p) ↔
      IsAffineRootPos P b p := by
  obtain ⟨j, k⟩ := p
  rcases a with _ | i
  · simp only [wallParam] at hp₁ hp₂
    simp only [wallParam, affWallPerm, mul_one, IsAffineRootPos,
      b.height_reflectionPerm b.highestRoot j]
    have hθ : 0 < b.height b.highestRoot := (RootPairing.Base.isPos_iff b).mp b.isPos_highestRoot
    have hlo := b.neg_height_highestRoot_le_height j
    have hhi := b.height_le_height_highestRoot j
    have hlo' := b.neg_height_highestRoot_le_height (P.reflectionPerm b.highestRoot j)
    have hhi' := b.height_le_height_highestRoot (P.reflectionPerm b.highestRoot j)
    rw [b.height_reflectionPerm b.highestRoot j] at hlo' hhi'
    have h₀ := b.height_ne_zero j
    have htop' : b.height j = b.height b.highestRoot → k ≠ 1 := fun h hk => hp₁ <| by
      rw [hk, not_ne_iff.mp fun hne => (b.height_lt_height_highestRoot hne).ne h]
    have hbot' : b.height j = -b.height b.highestRoot → k ≠ -1 := fun h hk => hp₂ <| by
      rw [hk, not_ne_iff.mp fun hne => (b.neg_height_highestRoot_lt_height hne).ne' h]
    set m := P.pairingIn ℤ j b.highestRoot
    have hm₁ : m ≤ 2 := by nlinarith
    have hm₂ : -2 ≤ m := by nlinarith
    interval_cases m <;> omega
  · simp only [wallParam] at hp₁ hp₂
    simp only [wallParam, affWallPerm, mul_zero, sub_zero, IsAffineRootPos]
    rcases eq_or_ne k 0 with rfl | hk
    · have hj₁ : j ≠ i.1 := fun h => hp₁ (by rw [h])
      have hj₂ : j ≠ P.reflectionPerm i.1 i.1 := fun h => hp₂ (by rw [h, neg_zero])
      have hpos := RootPairing.Base.isPos_reflectionPerm_iff P b i.2 hj₁ hj₂
      simp only [RootPairing.Base.isPos_iff] at hpos
      simpa [b.height_reflectionPerm_of_mem_support i.2] using hpos
    · simp [hk]

omit [Archimedean R] in
/-- Fundamental wall-crossing formula: reflecting a regular point `y` across wall `a` either
removes `wallPosRoot P b a` from `affineSepSet` (decreasing its size by `1`) or inserts it
(increasing its size by `1`). -/
theorem affineSepSet_wallReflection {y : N} (hy : ∀ j (k : ℤ), P.root' j y ≠ k)
    (a : Option b.support) :
    let w := wallPosRoot P b a
    let perm := affWallPerm P (wallParam P b a).1 (wallParam P b a).2
    (w ∈ affineSepSet P b y →
      affineSepSet P b (b.affineWallReflection a y) = perm '' (affineSepSet P b y \ {w})) ∧
    (w ∉ affineSepSet P b y →
      affineSepSet P b (b.affineWallReflection a y) = insert w (perm '' affineSepSet P b y)) := by
  intro w perm
  set j₀ := (wallParam P b a).1
  set c := (wallParam P b a).2
  set y' := b.affineWallReflection a y
  have hperm_def : perm = affWallPerm P j₀ c := rfl
  have hy'_eq : y' = P.affineCoreflection j₀ c y := by
    rw [show y' = b.affineWallReflection a y from rfl, affineWallReflection_eq_wallParam]
  have hy'val : ∀ j (k : ℤ),
      P.root' j y' < k ↔ P.root' (perm (j, k)).1 y < (perm (j, k)).2 := by
    intro j k
    rw [hy'_eq, P.root'_affineCoreflection_intCast]
    simp only [perm, affWallPerm, Int.cast_sub, Int.cast_mul]
    constructor <;> intro h <;> linarith
  have hw_cases : w = (j₀, c) ∨ w = (P.reflectionPerm j₀ j₀, -c) :=
    wallPosRoot_eq_wallParam_or_neg P b a
  have hw_flip : w ∈ affineSepSet P b y' ↔ w ∉ affineSepSet P b y := by
    have hwpos : IsAffineRootPos P b w := isAffineRootPos_wallPosRoot P b a
    simp only [affineSepSet, Set.mem_ofPred_eq, hwpos, true_and]
    rw [hy'val]
    rcases hw_cases with hw1 | hw2
    · have hp : perm w = (P.reflectionPerm j₀ j₀, -c) := by
        rw [hw1, hperm_def]; exact affWallPerm_wall P j₀ c
      rw [hp, hw1]
      simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]
      have hne := hy j₀ c
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> constructor <;> intro h <;> linarith
    · have hp : perm w = (j₀, c) := by
        rw [hw2, hperm_def]; exact affWallPerm_wall' P j₀ c
      rw [hp, hw2]
      simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg]
      have hne := hy j₀ c
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> constructor <;> intro h <;> linarith
  have hneg_not_mem : ∀ z, (perm w) ∉ affineSepSet P b z := by
    intro z hmem
    have hpos1 : IsAffineRootPos P b w := isAffineRootPos_wallPosRoot P b a
    have hpos2 : IsAffineRootPos P b (perm w) := hmem.1
    rcases hw_cases with hw1 | hw2
    · rw [hw1] at hpos1 hpos2
      rw [hperm_def, affWallPerm_wall P j₀ c] at hpos2
      rcases isAffineRootPos_xor_neg P b j₀ c with ⟨_, h⟩ | ⟨h, _⟩ <;> contradiction
    · rw [hw2] at hpos1 hpos2
      rw [hperm_def, affWallPerm_wall' P j₀ c] at hpos2
      rcases isAffineRootPos_xor_neg P b j₀ c with ⟨_, h⟩ | ⟨h, _⟩ <;> contradiction
  have hpos_of_ne : ∀ p : ι × ℤ, p ≠ w → p ≠ perm w →
      (IsAffineRootPos P b (perm p) ↔ IsAffineRootPos P b p) := by
    intro p hpw hpnw
    rcases hw_cases with hw1 | hw2
    · rw [hw1] at hpw hpnw; rw [hperm_def, affWallPerm_wall P j₀ c] at hpnw
      exact isAffineRootPos_affWallPerm_wallParam P b a hpw hpnw
    · rw [hw2] at hpw hpnw; rw [hperm_def, affWallPerm_wall' P j₀ c] at hpnw
      exact isAffineRootPos_affWallPerm_wallParam P b a hpnw hpw
  constructor
  · intro hw_in
    ext p
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hp
      have hpw : p ≠ w := fun heq => (hw_flip.mp (heq ▸ hp)) hw_in
      have hpnw : p ≠ perm w := fun heq => hneg_not_mem y' (heq ▸ hp)
      refine ⟨perm p, ⟨⟨(hpos_of_ne p hpw hpnw).mpr hp.1, (hy'val p.1 p.2).mp hp.2⟩, ?_⟩,
        affWallPerm_invol P j₀ c p⟩
      intro heq
      exact hpnw ((affWallPerm_invol P j₀ c p).symm.trans (congrArg perm heq))
    · rintro ⟨q, ⟨hq, hqw⟩, rfl⟩
      have hqnw : q ≠ perm w := fun heq => hneg_not_mem y (heq ▸ hq)
      exact ⟨(hpos_of_ne q hqw hqnw).mpr hq.1,
        (hy'val _ _).mpr (by rw [Prod.mk.eta, hperm_def, affWallPerm_invol]; exact hq.2)⟩
  · intro hw_out
    ext p
    simp only [Set.mem_insert_iff, Set.mem_image]
    constructor
    · intro hp
      by_cases hpw : p = w
      · exact Or.inl hpw
      · right
        have hpnw : p ≠ perm w := fun heq => hneg_not_mem y' (heq ▸ hp)
        exact ⟨perm p, ⟨(hpos_of_ne p hpw hpnw).mpr hp.1, (hy'val p.1 p.2).mp hp.2⟩,
          affWallPerm_invol P j₀ c p⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact hw_flip.mpr hw_out
      · have hqw : q ≠ w := fun heq => hw_out (heq ▸ hq)
        have hqnw : q ≠ perm w := fun heq => hneg_not_mem y (heq ▸ hq)
        exact ⟨(hpos_of_ne q hqw hqnw).mpr hq.1,
          (hy'val _ _).mpr (by rw [Prod.mk.eta, hperm_def, affWallPerm_invol]; exact hq.2)⟩

theorem ncard_affineSepSet_wallReflection {y : N} (hy : ∀ j (k : ℤ), P.root' j y ≠ k)
    (a : Option b.support) :
    (wallPosRoot P b a ∈ affineSepSet P b y →
      (affineSepSet P b (b.affineWallReflection a y)).ncard + 1 = (affineSepSet P b y).ncard) ∧
    (wallPosRoot P b a ∉ affineSepSet P b y →
      (affineSepSet P b (b.affineWallReflection a y)).ncard = (affineSepSet P b y).ncard + 1) := by
  have hfin := affineSepSet_finite P b y
  have hinj := affWallPerm_injective P (wallParam P b a).1 (wallParam P b a).2
  have ⟨h1, h2⟩ := affineSepSet_wallReflection P b hy a
  refine ⟨fun hin => ?_, fun hout => ?_⟩
  · rw [h1 hin, Set.ncard_image_of_injective _ hinj, Set.ncard_sdiff_singleton_add_one hin hfin]
  · have hnot : wallPosRoot P b a ∉
        affWallPerm P (wallParam P b a).1 (wallParam P b a).2 '' affineSepSet P b y := by
      rintro ⟨q, hq, hqw⟩
      have hq' := congrArg (affWallPerm P (wallParam P b a).1 (wallParam P b a).2) hqw
      rw [affWallPerm_invol] at hq'
      have hpos1 := isAffineRootPos_wallPosRoot P b a
      have hpos2 := hq.1
      rw [hq'] at hpos2
      rcases wallPosRoot_eq_wallParam_or_neg P b a with hw1 | hw2
      · rw [hw1] at hpos1 hpos2; rw [affWallPerm_wall] at hpos2
        rcases isAffineRootPos_xor_neg P b (wallParam P b a).1 (wallParam P b a).2 with
          ⟨_, h⟩ | ⟨h, _⟩ <;> contradiction
      · rw [hw2] at hpos1 hpos2; rw [affWallPerm_wall'] at hpos2
        rcases isAffineRootPos_xor_neg P b (wallParam P b a).1 (wallParam P b a).2 with
          ⟨_, h⟩ | ⟨h, _⟩ <;> contradiction
    rw [h2 hout, Set.ncard_insert_of_notMem hnot (hfin.image _),
      Set.ncard_image_of_injective _ hinj]

omit [Archimedean R] in
theorem affineSimpleRefl_injective : Function.Injective (affineSimpleRefl P b) := by
  intro a₁ a₂ h
  have h' : b.affineWallReflection a₁ = b.affineWallReflection a₂ := congrArg Subtype.val h
  have h1 := (affineSepSet_wallReflection P b (alcoveBasepoint_regular P b) a₁).2
    (by rw [affineSepSet_alcoveBasepoint]; simp)
  have h2 := (affineSepSet_wallReflection P b (alcoveBasepoint_regular P b) a₂).2
    (by rw [affineSepSet_alcoveBasepoint]; simp)
  rw [affineSepSet_alcoveBasepoint, Set.image_empty, h'] at h1
  rw [affineSepSet_alcoveBasepoint, Set.image_empty] at h2
  have hw : wallPosRoot P b a₁ = wallPosRoot P b a₂ :=
    Set.singleton_eq_singleton_iff.mp (by simpa using h1.symm.trans h2)
  rcases a₁ with _ | i₁ <;> rcases a₂ with _ | i₂
  · rfl
  · simp [wallPosRoot] at hw
  · simp [wallPosRoot] at hw
  · simp only [wallPosRoot, Prod.mk.injEq, and_true] at hw
    exact congrArg some (Subtype.ext hw)

/-- The affine Coxeter matrix on `Option b.support` given by orders of pairwise products of
affine wall reflections. -/
noncomputable def affineCoxeterMatrix : CoxeterMatrix (Option b.support) where
  M := Matrix.of fun a₁ a₂ => orderOf (affineSimpleRefl P b a₁ * affineSimpleRefl P b a₂)
  isSymm := by
    ext a₁ a₂
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h := orderOf_inv (affineSimpleRefl P b a₁ * affineSimpleRefl P b a₂)
    simpa [mul_inv_rev] using h
  diagonal a := by simp
  off_diagonal a₁ a₂ hne hord := by
    have h1 := orderOf_eq_one_iff.mp hord
    exact hne (affineSimpleRefl_injective P b
      ((eq_inv_of_mul_eq_one_left h1).trans (inv_affineSimpleRefl P b a₂)))

omit [Archimedean R] in
@[simp]
theorem affineCoxeterMatrix_apply (a₁ a₂ : Option b.support) :
    affineCoxeterMatrix P b a₁ a₂ = orderOf (affineSimpleRefl P b a₁ * affineSimpleRefl P b a₂) :=
  (rfl)

theorem alcoveLength_affineWordProd_le (ω : List (Option b.support)) :
    alcoveLength P b (affineWordProd P b ω).1 ≤ ω.length := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    simp only [affineWordProd_cons, Subgroup.coe_mul, coe_affineSimpleRefl, List.length_cons,
      alcoveLength, AffineEquiv.coe_mul, Function.comp_apply] at ih ⊢
    have hreg := P.root'_apply_ne_intCast_of_mem_affineWeylGroup (affineWordProd P b ω).2
      (alcoveBasepoint_regular P b)
    have ⟨h1, h2⟩ := ncard_affineSepSet_wallReflection P b hreg a
    by_cases hmem : wallPosRoot P b a ∈ affineSepSet P b ((affineWordProd P b ω).1
        (alcoveBasepoint P b))
    · have := h1 hmem; omega
    · have := h2 hmem; omega

theorem eq_one_of_alcoveLength_eq_zero {g : P.affineWeylGroup} (hg : alcoveLength P b g.1 = 0) :
    g = 1 := by
  have hfin := affineSepSet_finite P b (g.1 (alcoveBasepoint P b))
  have hemp : affineSepSet P b (g.1 (alcoveBasepoint P b)) = ∅ :=
    (Set.ncard_eq_zero hfin).mp hg
  have hreg := P.root'_apply_ne_intCast_of_mem_affineWeylGroup g.2 (alcoveBasepoint_regular P b)
  have hmem : g.1 (alcoveBasepoint P b) ∈ RootPairing.fundamentalAlcove P b := by
    rw [RootPairing.mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b]
    intro a
    have hnot : wallPosRoot P b a ∉ affineSepSet P b (g.1 (alcoveBasepoint P b)) := by
      rw [hemp]; exact Set.notMem_empty _
    rw [mem_affineSepSet_wallPosRoot_iff] at hnot
    push Not at hnot
    refine lt_of_le_of_ne hnot ?_
    rcases a with _ | i
    · rw [RootPairing.Base.affineSimpleRoot_none, ne_comm, sub_ne_zero]
      simpa using (hreg b.highestRoot 1).symm
    · rw [RootPairing.Base.affineSimpleRoot_some]
      simpa using (hreg i.1 0).symm
  exact Subtype.ext (P.eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove b g.2
    (alcoveBasepoint_mem P b) hmem)

theorem exists_affineWordProd_eq_length (g : P.affineWeylGroup) :
    ∃ ω : List (Option b.support), affineWordProd P b ω = g ∧ ω.length = alcoveLength P b g.1 := by
  suffices h : ∀ n : ℕ, ∀ g : P.affineWeylGroup, alcoveLength P b g.1 = n →
      ∃ ω : List (Option b.support), affineWordProd P b ω = g ∧ ω.length = n from
    h (alcoveLength P b g.1) g rfl
  intro n
  induction n with
  | zero =>
    intro g hg
    exact ⟨[], by simp [eq_one_of_alcoveLength_eq_zero P b hg], rfl⟩
  | succ n ih =>
    intro g hg
    have hne : g ≠ 1 := by
      rintro rfl; simp at hg
    have hnotA : g.1 (alcoveBasepoint P b) ∉ RootPairing.fundamentalAlcove P b := fun hA =>
      hne (Subtype.ext (P.eq_one_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove b g.2
        (alcoveBasepoint_mem P b) hA))
    rw [RootPairing.mem_fundamentalAlcove_iff_forall_affineSimpleRoot_pos b] at hnotA
    push Not at hnotA
    obtain ⟨a, ha⟩ := hnotA
    have hreg := P.root'_apply_ne_intCast_of_mem_affineWeylGroup g.2 (alcoveBasepoint_regular P b)
    have hlt : b.affineSimpleRoot a (g.1 (alcoveBasepoint P b)) < 0 := by
      refine lt_of_le_of_ne ha ?_
      rcases a with _ | i
      · rw [RootPairing.Base.affineSimpleRoot_none, sub_ne_zero]
        simpa using (hreg b.highestRoot 1).symm
      · rw [RootPairing.Base.affineSimpleRoot_some]
        simpa using hreg i.1 0
    have hmem : wallPosRoot P b a ∈ affineSepSet P b (g.1 (alcoveBasepoint P b)) :=
      (mem_affineSepSet_wallPosRoot_iff P b _ a).mpr hlt
    have hdec := (ncard_affineSepSet_wallReflection P b hreg a).1 hmem
    have hlen' : alcoveLength P b (affineSimpleRefl P b a * g).1 = n := by
      simp only [alcoveLength, Subgroup.coe_mul, coe_affineSimpleRefl, AffineEquiv.coe_mul,
        Function.comp_apply] at hdec hg ⊢
      omega
    obtain ⟨ω, hω, hωlen⟩ := ih (affineSimpleRefl P b a * g) hlen'
    refine ⟨a :: ω, ?_, by simp [hωlen]⟩
    rw [affineWordProd_cons, hω, ← mul_assoc, affineSimpleRefl_mul_self, one_mul]

omit [Archimedean R] in
/-- **Gallery lemma**: if an affine hyperplane `α_j = k` separates `alcoveBasepoint P b` from
`g (alcoveBasepoint P b)` and `ω` is any word spelling `g`, then `s_{j, k}` is conjugate to some
letter `ω[r]` by the prefix `ω.take r` and left-multiplying `g` by `s_{j, k}` deletes `ω[r]`. -/
theorem exists_word_eraseIdx_of_sep (ω : List (Option b.support)) (p : ι × ℤ)
    (hsep : (P.root' p.1 (alcoveBasepoint P b) - (p.2 : R)) *
        (P.root' p.1 ((affineWordProd P b ω).1 (alcoveBasepoint P b)) - (p.2 : R)) < 0) :
    ∃ r : ℕ, ∃ hr : r < ω.length,
      (⟨P.affineCoreflection p.1 p.2, P.affineCoreflection_mem_affineWeylGroup p.1 p.2⟩ :
        P.affineWeylGroup) =
          affineWordProd P b (ω.take r) * affineSimpleRefl P b (ω[r]'hr) *
            (affineWordProd P b (ω.take r))⁻¹ ∧
      (⟨P.affineCoreflection p.1 p.2, P.affineCoreflection_mem_affineWeylGroup p.1 p.2⟩ :
        P.affineWeylGroup) * affineWordProd P b ω = affineWordProd P b (ω.eraseIdx r) := by
  induction ω generalizing p with
  | nil =>
    simp only [affineWordProd_nil, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq] at hsep
    exact absurd hsep (not_lt.mpr (mul_self_nonneg _))
  | cons a ω ih =>
    set s := affineSimpleRefl P b a
    set g' := affineWordProd P b ω
    set x₀ := alcoveBasepoint P b
    have hs_ext : s.1 ∈ P.extendedAffineWeylGroup :=
      P.affineWeylGroup_le_extendedAffineWeylGroup s.2
    have hval1_ne : P.root' p.1 (s.1 x₀) - (p.2 : R) ≠ 0 :=
      sub_ne_zero.mpr (P.root'_apply_ne_intCast_of_mem_affineWeylGroup s.2
        (alcoveBasepoint_regular P b) p.1 p.2)
    by_cases hcross : (P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 (s.1 x₀) - (p.2 : R)) < 0
    · have hsep_s : affineSepSet P b (s.1 x₀) = {wallPosRoot P b a} := by
        have h := (affineSepSet_wallReflection P b (alcoveBasepoint_regular P b) a).2
          (by rw [affineSepSet_alcoveBasepoint]; simp)
        simpa [s, x₀, affineSepSet_alcoveBasepoint] using h
      have hp_eq : p = wallPosRoot P b a ∨ affRootNeg P p = wallPosRoot P b a := by
        rcases mul_neg_iff.mp hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hmem : p ∈ affineSepSet P b (s.1 x₀) :=
            (mem_affineSepSet_iff_lt_lt P b _ p).mpr ⟨by linarith, by linarith⟩
          rwa [hsep_s, Set.mem_singleton_iff] at hmem
        · right
          have hn1 := root'_affRootNeg_sub P p x₀
          have hn2 := root'_affRootNeg_sub P p (s.1 x₀)
          have hmem : affRootNeg P p ∈ affineSepSet P b (s.1 x₀) :=
            (mem_affineSepSet_iff_lt_lt P b _ _).mpr ⟨by linarith, by linarith⟩
          rwa [hsep_s, Set.mem_singleton_iff] at hmem
      have hrefl : P.affineCoreflection p.1 p.2 = s.1 := by
        rcases hp_eq with rfl | hneg
        · exact affineCoreflection_wallPosRoot P b a
        · rw [← affineCoreflection_reflectionPerm_self P p.1 p.2]
          change P.affineCoreflection (affRootNeg P p).1 (affRootNeg P p).2 = s.1
          rw [hneg]
          exact affineCoreflection_wallPosRoot P b a
      refine ⟨0, Nat.zero_lt_succ _, ?_, ?_⟩
      · apply Subtype.ext
        simpa [s, affineWordProd_nil] using hrefl
      · apply Subtype.ext
        simp only [Subgroup.coe_mul, List.eraseIdx_zero, List.tail_cons, affineWordProd_cons]
        rw [hrefl, ← mul_assoc, show s.1 * s.1 = 1 from b.affineWallReflection_mul_self a, one_mul]
    · push Not at hcross
      have hpos_prod : 0 < (P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 (s.1 x₀) - (p.2 : R)) := by
        refine lt_of_le_of_ne hcross (Ne.symm (mul_ne_zero ?_ hval1_ne))
        exact sub_ne_zero.mpr (alcoveBasepoint_regular P b p.1 p.2)
      have hsep2 : (P.root' p.1 (s.1 x₀) - (p.2 : R)) *
          (P.root' p.1 (s.1 (g'.1 x₀)) - (p.2 : R)) < 0 := by
        have hsq : 0 < (P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 x₀ - (p.2 : R)) :=
          mul_self_pos.mpr (sub_ne_zero.mpr (alcoveBasepoint_regular P b p.1 p.2))
        have hmul : ((P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 (s.1 x₀) - (p.2 : R))) *
            ((P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 (s.1 (g'.1 x₀)) - (p.2 : R))) < 0 := by
          exact mul_neg_of_pos_of_neg hpos_prod
            (by simpa [s, g', x₀, affineWordProd_cons] using hsep)
        have hre : ((P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 (s.1 x₀) - (p.2 : R))) *
            ((P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 (s.1 (g'.1 x₀)) - (p.2 : R))) =
            ((P.root' p.1 x₀ - (p.2 : R)) * (P.root' p.1 x₀ - (p.2 : R))) *
              ((P.root' p.1 (s.1 x₀) - (p.2 : R)) *
                (P.root' p.1 (s.1 (g'.1 x₀)) - (p.2 : R))) := by ring
        rw [hre] at hmul
        exact (mul_neg_iff.mp hmul).resolve_right (fun h => absurd h.1 (not_lt.mpr hsq.le)) |>.2
      set q := affRootAct P (inv_mem hs_ext) p
      have hq_sub : ∀ z : N, P.root' q.1 z - (q.2 : R) = P.root' p.1 (s.1 z) - (p.2 : R) := by
        intro z
        have hss : b.affineWallReflection a (b.affineWallReflection a z) = z :=
          congrArg (fun f : N ≃ᵃ[R] N => f z) (b.affineWallReflection_mul_self a)
        have h := root'_affRootAct_sub P (inv_mem hs_ext) p (s.1 z)
        simpa [q, s, AffineEquiv.inv_def, b.symm_affineWallReflection, hss] using h
      have hq_sep : (P.root' q.1 x₀ - (q.2 : R)) * (P.root' q.1 (g'.1 x₀) - (q.2 : R)) < 0 := by
        rw [hq_sub x₀, hq_sub (g'.1 x₀)]; exact hsep2
      obtain ⟨r, hr, hconj, herase⟩ := ih q hq_sep
      have hconj_pq : P.affineCoreflection p.1 p.2 =
          s.1 * P.affineCoreflection q.1 q.2 * s.1⁻¹ := by
        have h1 := conj_affineCoreflection_eq_affRootAct P (inv_mem hs_ext) p
        rw [← h1]
        group
      refine ⟨r + 1, Nat.succ_lt_succ hr, ?_, ?_⟩
      · apply Subtype.ext
        have hc := congrArg Subtype.val hconj
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, List.take_succ_cons, affineWordProd_cons,
          List.getElem_cons_succ, mul_inv_rev] at hc ⊢
        rw [hconj_pq, hc]
        dsimp only [s]
        group
      · apply Subtype.ext
        have he := congrArg Subtype.val herase
        simp only [Subgroup.coe_mul, List.eraseIdx_cons_succ, affineWordProd_cons] at he ⊢
        rw [hconj_pq]
        have hs1 : s.1⁻¹ * s.1 = 1 := inv_mul_cancel s.1
        calc
          s.1 * P.affineCoreflection q.1 q.2 * s.1⁻¹ * (s.1 * g'.1)
              = s.1 * (P.affineCoreflection q.1 q.2 * ((s.1⁻¹ * s.1) * g'.1)) := by group
          _ = s.1 * (P.affineCoreflection q.1 q.2 * g'.1) := by rw [hs1, one_mul]
          _ = s.1 * (affineWordProd P b (ω.eraseIdx r)).1 := by rw [he]

/-- Canonical homomorphism from the abstract affine Coxeter group to `P.affineWeylGroup`. -/
noncomputable def affineCoxeterHom :
    (affineCoxeterMatrix P b).Group →* P.affineWeylGroup :=
  (affineCoxeterMatrix P b).toCoxeterSystem.lift
    ⟨affineSimpleRefl P b, fun _ _ => pow_orderOf_eq_one _⟩

omit [Archimedean R] in
@[simp]
theorem affineCoxeterHom_apply_simple (a : Option b.support) :
    affineCoxeterHom P b ((affineCoxeterMatrix P b).simple a) = affineSimpleRefl P b a :=
  (affineCoxeterMatrix P b).toCoxeterSystem.lift_apply_simple
    (fun _ _ => pow_orderOf_eq_one _) a

omit [Archimedean R] in
@[simp]
theorem affineCoxeterHom_wordProd (ω : List (Option b.support)) :
    affineCoxeterHom P b ((affineCoxeterMatrix P b).toCoxeterSystem.wordProd ω) =
      affineWordProd P b ω := by
  simp [CoxeterSystem.wordProd, affineWordProd, map_list_prod, Function.comp_def]

omit [Archimedean R] in
private theorem orderOf_affineCoxeterHom_simple_mul_simple (a₁ a₂ : Option b.support) :
    orderOf (affineCoxeterHom P b ((affineCoxeterMatrix P b).toCoxeterSystem.simple a₁) *
      affineCoxeterHom P b ((affineCoxeterMatrix P b).toCoxeterSystem.simple a₂)) =
        affineCoxeterMatrix P b a₁ a₂ := by
  simp

private theorem isLeast_alcoveLength_affineCoxeterHom (g : P.affineWeylGroup) :
    IsLeast {n | ∃ ω : List (Option b.support),
      affineCoxeterHom P b ((affineCoxeterMatrix P b).toCoxeterSystem.wordProd ω) = g ∧
        ω.length = n} (alcoveLength P b g.1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ω, hω, hlen⟩ := exists_affineWordProd_eq_length P b g
    exact ⟨ω, by rw [affineCoxeterHom_wordProd, hω], hlen⟩
  · rintro n ⟨ω, hω, rfl⟩
    rw [affineCoxeterHom_wordProd] at hω
    rw [← hω]
    exact alcoveLength_affineWordProd_le P b ω

private theorem exchange_affineCoxeterHom (ω : List (Option b.support)) (a : Option b.support)
    (hω : alcoveLength P b (affineCoxeterHom P b
      ((affineCoxeterMatrix P b).toCoxeterSystem.wordProd ω)).1 = ω.length)
    (hle : alcoveLength P b (affineCoxeterHom P b
      ((affineCoxeterMatrix P b).toCoxeterSystem.wordProd ω *
        (affineCoxeterMatrix P b).toCoxeterSystem.simple a)).1 ≤ ω.length) :
    ∃ r < ω.length,
      affineCoxeterHom P b ((affineCoxeterMatrix P b).toCoxeterSystem.wordProd (ω.eraseIdx r)) =
        affineCoxeterHom P b ((affineCoxeterMatrix P b).toCoxeterSystem.wordProd ω *
          (affineCoxeterMatrix P b).toCoxeterSystem.simple a) := by
  simp only [map_mul, affineCoxeterHom_wordProd, CoxeterMatrix.toCoxeterSystem_simple,
    affineCoxeterHom_apply_simple] at hω hle ⊢
  set g := affineWordProd P b ω
  set s := affineSimpleRefl P b a
  have hg_ext : g.1 ∈ P.extendedAffineWeylGroup := P.affineWeylGroup_le_extendedAffineWeylGroup g.2
  have hgs_ext : (g * s).1 ∈ P.extendedAffineWeylGroup :=
    P.affineWeylGroup_le_extendedAffineWeylGroup (g * s).2
  have hinv_le : alcoveLength P b (s * g⁻¹).1 ≤ alcoveLength P b g⁻¹.1 := by
    have h1 : (s * g⁻¹).1 = (g * s).1⁻¹ := by
      simp [s, mul_inv_rev]
    rw [h1, alcoveLength_inv_of_mem_extendedAffineWeylGroup P b hgs_ext,
      show g⁻¹.1 = g.1⁻¹ from rfl,
      alcoveLength_inv_of_mem_extendedAffineWeylGroup P b hg_ext, hω]
    exact hle
  have hreg_inv := P.root'_apply_ne_intCast_of_mem_affineWeylGroup g⁻¹.2
    (alcoveBasepoint_regular P b)
  have hw_mem : wallPosRoot P b a ∈ affineSepSet P b (g⁻¹.1 (alcoveBasepoint P b)) := by
    by_contra hnot
    have hinc := (ncard_affineSepSet_wallReflection P b hreg_inv a).2 hnot
    dsimp only [s] at hinv_le
    simp only [alcoveLength, Subgroup.coe_mul, coe_affineSimpleRefl, AffineEquiv.coe_mul,
      Function.comp_apply] at hinv_le
    omega
  set q := affRootAct P hg_ext (wallPosRoot P b a)
  have hq_sep : (P.root' q.1 (alcoveBasepoint P b) - (q.2 : R)) *
      (P.root' q.1 (g.1 (alcoveBasepoint P b)) - (q.2 : R)) < 0 := by
    rw [mem_affineSepSet_iff_lt_lt] at hw_mem
    have h1 := root'_affRootAct_sub P hg_ext (wallPosRoot P b a) (alcoveBasepoint P b)
    have h2 := root'_affRootAct_sub P hg_ext (wallPosRoot P b a) (g.1⁻¹ (alcoveBasepoint P b))
    simp only [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply] at h2
    have hginv : g⁻¹.1 (alcoveBasepoint P b) = g.1.symm (alcoveBasepoint P b) := rfl
    rw [hginv] at hw_mem
    dsimp only [q]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hq_refl : P.affineCoreflection q.1 q.2 = g.1 * s.1 * g.1⁻¹ := by
    rw [← conj_affineCoreflection_eq_affRootAct P hg_ext (wallPosRoot P b a),
      affineCoreflection_wallPosRoot P b a]
    rfl
  obtain ⟨r, hr, -, herase⟩ := exists_word_eraseIdx_of_sep P b ω q hq_sep
  refine ⟨r, hr, ?_⟩
  rw [← herase]
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  rw [hq_refl, show affineWordProd P b ω = g from rfl]
  group

/-- **The affine Weyl group is a Coxeter system.** -/
noncomputable def affineCoxeterSystem :
    CoxeterSystem (affineCoxeterMatrix P b) P.affineWeylGroup :=
  (affineCoxeterMatrix P b).toCoxeterSystem.ofExchange (affineCoxeterHom P b)
    (fun g => alcoveLength P b g.1) (orderOf_affineCoxeterHom_simple_mul_simple P b)
    (isLeast_alcoveLength_affineCoxeterHom P b) (exchange_affineCoxeterHom P b)

@[simp]
theorem affineCoxeterSystem_simple (a : Option b.support) :
    (affineCoxeterSystem P b).simple a = affineSimpleRefl P b a := by
  rw [affineCoxeterSystem, CoxeterSystem.ofExchange_simple, CoxeterMatrix.toCoxeterSystem_simple,
    affineCoxeterHom_apply_simple]

@[simp]
theorem affineCoxeterSystem_wordProd (ω : List (Option b.support)) :
    (affineCoxeterSystem P b).wordProd ω = affineWordProd P b ω := by
  rw [affineCoxeterSystem, CoxeterSystem.ofExchange_wordProd, affineCoxeterHom_wordProd]

@[simp]
theorem length_affineCoxeterSystem (g : P.affineWeylGroup) :
    (affineCoxeterSystem P b).length g = alcoveLength P b g.1 :=
  CoxeterSystem.length_ofExchange _ _ _ _ _ g

/-- Every affine coreflection `s_{j, k}` is a Coxeter reflection of `affineCoxeterSystem P b`. -/
theorem isReflection_affineCoreflection (j : ι) (k : ℤ) :
    (affineCoxeterSystem P b).IsReflection
      ⟨P.affineCoreflection j k, P.affineCoreflection_mem_affineWeylGroup j k⟩ := by
  set t : P.affineWeylGroup :=
    ⟨P.affineCoreflection j k, P.affineCoreflection_mem_affineWeylGroup j k⟩
  obtain ⟨ω, hω, -⟩ := exists_affineWordProd_eq_length P b t
  have hsep : (P.root' j (alcoveBasepoint P b) - (k : R)) *
      (P.root' j ((affineWordProd P b ω).1 (alcoveBasepoint P b)) - (k : R)) < 0 := by
    rw [hω]
    change (P.root' j (alcoveBasepoint P b) - (k : R)) *
      (P.root' j (P.affineCoreflection j k (alcoveBasepoint P b)) - (k : R)) < 0
    rw [P.root'_affineCoreflection_self]
    have hne : P.root' j (alcoveBasepoint P b) - (k : R) ≠ 0 :=
      sub_ne_zero.mpr (alcoveBasepoint_regular P b j k)
    have hsq : 0 < (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j (alcoveBasepoint P b) - (k : R)) := mul_self_pos.mpr hne
    linarith
  obtain ⟨r, hr, hconj, -⟩ := exists_word_eraseIdx_of_sep P b ω (j, k) hsep
  refine ⟨affineWordProd P b (ω.take r), ω[r]'hr, ?_⟩
  rw [affineCoxeterSystem_simple]
  exact hconj

/-- The Coxeter reflections of `affineCoxeterSystem P b` are precisely the affine coreflections
`P.affineCoreflection j k`. -/
theorem isReflection_affineCoxeterSystem_iff (t : P.affineWeylGroup) :
    (affineCoxeterSystem P b).IsReflection t ↔
      ∃ (j : ι) (k : ℤ), t.1 = P.affineCoreflection j k := by
  constructor
  · rintro ⟨u, a, rfl⟩
    rw [affineCoxeterSystem_simple]
    have hu_ext : u.1 ∈ P.extendedAffineWeylGroup :=
      P.affineWeylGroup_le_extendedAffineWeylGroup u.2
    refine ⟨(affRootAct P hu_ext (wallPosRoot P b a)).1,
      (affRootAct P hu_ext (wallPosRoot P b a)).2, ?_⟩
    rw [← conj_affineCoreflection_eq_affRootAct P hu_ext (wallPosRoot P b a),
      affineCoreflection_wallPosRoot P b a]
    rfl
  · rintro ⟨j, k, ht⟩
    have hEq : t = ⟨P.affineCoreflection j k, P.affineCoreflection_mem_affineWeylGroup j k⟩ :=
      Subtype.ext ht
    rw [hEq]
    exact isReflection_affineCoreflection P b j k

/-- **Bruhat step by an affine reflection iff hyperplane separation**: multiplying `y` on the
left by `t = s_{j, k}` moves strictly down in the Bruhat order iff the hyperplane `α_j = k`
separates `alcoveBasepoint P b` from `y (alcoveBasepoint P b)`. -/
theorem bruhatStep_affineCoreflection_mul_iff (y : P.affineWeylGroup) (j : ι) (k : ℤ) :
    let t : P.affineWeylGroup :=
      ⟨P.affineCoreflection j k, P.affineCoreflection_mem_affineWeylGroup j k⟩
    (affineCoxeterSystem P b).BruhatStep (t * y) y ↔
      (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j (y.1 (alcoveBasepoint P b)) - (k : R)) < 0 := by
  intro t
  have ht : (affineCoxeterSystem P b).IsReflection t := isReflection_affineCoreflection P b j k
  have ht2 : t * t = 1 := Subtype.ext (P.affineCoreflection_mul_self j k)
  have hlen_lt_of_sep : ∀ z : P.affineWeylGroup,
      (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j (z.1 (alcoveBasepoint P b)) - (k : R)) < 0 →
      (affineCoxeterSystem P b).length (t * z) < (affineCoxeterSystem P b).length z := by
    intro z hsep
    obtain ⟨ω, hω, hlen⟩ := exists_affineWordProd_eq_length P b z
    have hsep' : (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j ((affineWordProd P b ω).1 (alcoveBasepoint P b)) - (k : R)) < 0 := by
      rwa [hω]
    obtain ⟨r, hr, -, herase⟩ := exists_word_eraseIdx_of_sep P b ω (j, k) hsep'
    rw [hω] at herase
    rw [length_affineCoxeterSystem, length_affineCoxeterSystem, herase]
    have hle := alcoveLength_affineWordProd_le P b (ω.eraseIdx r)
    rw [List.length_eraseIdx_of_lt hr] at hle
    omega
  constructor
  · intro hstep
    have hlt := hstep.length_lt
    by_contra hnot
    push Not at hnot
    have hne1 : P.root' j (alcoveBasepoint P b) - (k : R) ≠ 0 :=
      sub_ne_zero.mpr (alcoveBasepoint_regular P b j k)
    have hne2 : P.root' j (y.1 (alcoveBasepoint P b)) - (k : R) ≠ 0 :=
      sub_ne_zero.mpr (P.root'_apply_ne_intCast_of_mem_affineWeylGroup y.2
        (alcoveBasepoint_regular P b) j k)
    have hpos : 0 < (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j (y.1 (alcoveBasepoint P b)) - (k : R)) :=
      lt_of_le_of_ne hnot (Ne.symm (mul_ne_zero hne1 hne2))
    have hsep_ty : (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j ((t * y).1 (alcoveBasepoint P b)) - (k : R)) < 0 := by
      change (P.root' j (alcoveBasepoint P b) - (k : R)) *
        (P.root' j (P.affineCoreflection j k (y.1 (alcoveBasepoint P b))) - (k : R)) < 0
      rw [P.root'_affineCoreflection_self]
      linarith
    have hgt := hlen_lt_of_sep (t * y) hsep_ty
    rw [← mul_assoc, ht2, one_mul] at hgt
    omega
  · intro hsep
    have hlt := hlen_lt_of_sep y hsep
    have hstep := (affineCoxeterSystem P b).bruhatStep_mul_left ht (u := t * y)
      (by rwa [← mul_assoc, ht2, one_mul])
    rwa [← mul_assoc, ht2, one_mul] at hstep

end AffineCoxeter

end RootPairing.AffineCoxeter
