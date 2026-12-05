module

public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import PaperLib.GroupTheory.Coxeter.TitsCone
public import PaperLib.GroupTheory.Coxeter.TwistedBruhat

import Mathlib.Tactic.Group

/-!
# Weyl Distance, Non-Minimal Gallery Separation, and Relative Bruhat Orders

Let `cs : CoxeterSystem M W` be an arbitrary (possibly infinite) Coxeter system on a group `W`
with simple reflections indexed by `B`, with no finiteness assumptions on `B` or `W`. Viewing `W`
as the chamber set of its thin Coxeter complex under left translation, this module develops:

1. **Weyl distance, gallery distance, and parabolic gates**: `cs.weylDist v w = v⁻¹ * w` and
   `cs.natDist v w = cs.length (v⁻¹ * w)`, left invariance, metric triangle inequalities, and
   parabolic gate decomposition along `cs.parabolic J` via `cs.leftParabolicPart J` and
   `cs.minimalRightCosetRep J`.
2. **Ronan's non-minimal gallery reflection separation lemma**: whenever
   `cs.natDist v₁ w < cs.natDist v₁ v₂ + cs.natDist v₂ w`, there exists a reflection `r` of `cs`
   with `cs.BruhatLT (v₁⁻¹ * w) (v₁⁻¹ * (r * w))` and `cs.BruhatLT (v₂⁻¹ * (r * w)) (v₂⁻¹ * w)`,
   together with its restriction to `cs.parabolic J`.
3. **Muthiah–Orr relative length and relative Bruhat order**: `cs.relativeLength v w` defined via
   `cs.rootInversions`, its `cs.leftInversions` reformulation, simple-reflection recursion,
   reduced-word induction proof of `cs.relativeLength v w = (cs.length (v⁻¹ * w) : ℤ) -
   (cs.length v : ℤ)`, `cs.RelativeBruhatStep v`, `cs.RelativeBruhatLE v`, `cs.RelativeBruhatLT v`,
   `cs.relativeBruhatPartialOrder v`, `cs.relativeBruhatOrderIso v` (`w ↦ v⁻¹ * w`), strict
   monotonicity, minimum element `v`, hyperplane wall-side criteria, interval finiteness, graded
   covers, and `[Nontrivial]` witnesses in types `A₂` and `I₂(∞)`.

## Main declarations

* `CoxeterSystem.weylDist`, `CoxeterSystem.natDist`, `CoxeterSystem.natDist_triangle`,
  `CoxeterSystem.sub_natDist_le`, `CoxeterSystem.inv_mul_eq_mul_minimalRightCosetRep`,
  `CoxeterSystem.natDist_mul_parabolic`, `CoxeterSystem.natDist_eq_add_mul_parabolic_iff`.
* `CoxeterSystem.exists_isReflection_bruhatLT_of_lt_add`,
  `CoxeterSystem.exists_mem_parabolic_isReflection_bruhatLT_of_lt_add`.
* `CoxeterSystem.relativeLength`, `CoxeterSystem.relativeLength_eq_leftInversions`,
  `CoxeterSystem.relativeLength_simple_mul_of_lt`, `CoxeterSystem.relativeLength_eq`,
  `CoxeterSystem.relativeLength_sub_relativeLength`.
* `CoxeterSystem.RelativeBruhatStep`, `CoxeterSystem.RelativeBruhatLE`,
  `CoxeterSystem.RelativeBruhatLT`, `CoxeterSystem.relativeBruhatStep_iff_bruhatStep`,
  `CoxeterSystem.relativeBruhatLE_iff_bruhatLE`, `CoxeterSystem.relativeBruhatLT_iff_bruhatLT`,
  `CoxeterSystem.relativeBruhatPartialOrder`, `CoxeterSystem.relativeBruhatOrderIso`,
  `CoxeterSystem.strictMono_relativeLength`, `CoxeterSystem.self_relativeBruhatLE`.
* `CoxeterSystem.bruhatLT_reflectionOfPosRoot_mul_iff`,
  `CoxeterSystem.reflectionOfPosRoot_mul_bruhatLT_iff`,
  `CoxeterSystem.relativeBruhatLT_reflectionOfPosRoot_mul_iff`,
  `CoxeterSystem.reflectionOfPosRoot_mul_relativeBruhatLT_iff`,
  `CoxeterSystem.relativeBruhatInterval`, `CoxeterSystem.finite_relativeBruhatInterval`,
  `CoxeterSystem.relativeBruhat_covBy_iff`,
  `CoxeterSystem.exists_relativeBruhatLT_between_of_one_lt_sub`.
* `CoxeterSystem.exists_relativeBruhat_witness_permCoxeterSystem`,
  `CoxeterSystem.exists_relativeBruhat_witness_infiniteDihedral`.
-/

public section

namespace CoxeterSystem

/-! ### Weyl distance, numerical gallery distance, and parabolic gate factorization -/

section WeylAndNatDist

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **Weyl** (or **vectorial**) **chamber distance** `δ(v, w) = v⁻¹ * w` on `W`. -/
def weylDist (_ : CoxeterSystem M W) (v w : W) : W := v⁻¹ * w

theorem weylDist_def (v w : W) : cs.weylDist v w = v⁻¹ * w := (rfl)

@[simp, grind =] theorem weylDist_apply (v w : W) : cs.weylDist v w = v⁻¹ * w := (rfl)

/-- The Weyl distance from any element `v` to itself is `1`. -/
theorem weylDist_self (v : W) : cs.weylDist v v = 1 := inv_mul_cancel v

/-- The Weyl distance `cs.weylDist v w` equals `1` if and only if `v = w`. -/
theorem weylDist_eq_one_iff {v w : W} : cs.weylDist v w = 1 ↔ v = w := inv_mul_eq_one

/-- Inverting `cs.weylDist v w` reverses the arguments to `cs.weylDist w v`. -/
theorem weylDist_inv (v w : W) : (cs.weylDist v w)⁻¹ = cs.weylDist w v := by simp

/-- Reversing the arguments of `cs.weylDist` inverts the Weyl distance. -/
theorem weylDist_symm (v w : W) : cs.weylDist w v = (cs.weylDist v w)⁻¹ := by simp

/-- Diagonal left multiplication preserves `cs.weylDist`. -/
theorem weylDist_mul_left (r v w : W) : cs.weylDist (r * v) (r * w) = cs.weylDist v w := by
  simp [mul_assoc]

/-- Multiplicative Chasles identity `δ(u, v) * δ(v, w) = δ(u, w)` for `cs.weylDist`. -/
theorem weylDist_mul_weylDist (u v w : W) :
    cs.weylDist u v * cs.weylDist v w = cs.weylDist u w := by simp [mul_assoc]

/-- The **numerical chamber** (or **gallery**) **distance** `d(v, w) = ℓ(v⁻¹ * w)` on `W`. -/
noncomputable def natDist (v w : W) : ℕ := cs.length (v⁻¹ * w)

theorem natDist_def (v w : W) : cs.natDist v w = cs.length (v⁻¹ * w) := (rfl)

@[simp, grind =] theorem natDist_apply (v w : W) : cs.natDist v w = cs.length (v⁻¹ * w) := (rfl)

/-- The numerical gallery distance is the Coxeter length of `cs.weylDist v w`. -/
theorem natDist_eq_length_weylDist (v w : W) :
    cs.natDist v w = cs.length (cs.weylDist v w) := (rfl)

/-- The gallery distance from any element `v` to itself is `0`. -/
theorem natDist_self (v : W) : cs.natDist v v = 0 := by simp

/-- Symmetry of the numerical gallery distance `cs.natDist`. -/
theorem natDist_comm (v w : W) : cs.natDist v w = cs.natDist w v := by
  rw [natDist_apply, natDist_apply, ← cs.length_inv, mul_inv_rev, inv_inv]

/-- Diagonal left multiplication is an isometry for `cs.natDist`. -/
theorem natDist_mul_left (r v w : W) : cs.natDist (r * v) (r * w) = cs.natDist v w := by
  simp [mul_assoc]

/-- Non-degeneracy of `cs.natDist`: `cs.natDist v w = 0` if and only if `v = w`. -/
theorem natDist_eq_zero_iff {v w : W} : cs.natDist v w = 0 ↔ v = w := by
  rw [natDist_apply, cs.length_eq_zero_iff, inv_mul_eq_one]

/-- Triangle inequality for the gallery distance `cs.natDist`. -/
theorem natDist_triangle (u v w : W) : cs.natDist u w ≤ cs.natDist u v + cs.natDist v w := by
  rw [natDist_apply, natDist_apply, natDist_apply,
    show u⁻¹ * w = (u⁻¹ * v) * (v⁻¹ * w) by group]
  exact cs.length_mul_le (u⁻¹ * v) (v⁻¹ * w)

/-- Reverse triangle inequality `(d(v, w) : ℤ) - (d(u, w) : ℤ) ≤ d(u, v)` in `ℤ`. -/
theorem sub_natDist_le (u v w : W) :
    (cs.natDist v w : ℤ) - (cs.natDist u w : ℤ) ≤ cs.natDist u v := by
  have htri := cs.natDist_triangle v u w; rw [cs.natDist_comm v u] at htri; omega

/-- Algebraic parabolic factorization `(v * z)⁻¹ * w = (z⁻¹ * (v⁻¹ * w)_J) * ʲ(v⁻¹ * w)`. -/
theorem inv_mul_eq_mul_minimalRightCosetRep (J : Set B) (v w z : W) :
    (v * z)⁻¹ * w =
      (z⁻¹ * cs.leftParabolicPart J (v⁻¹ * w)) * cs.minimalRightCosetRep J (v⁻¹ * w) := by
  rw [mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep, mul_inv_rev, mul_assoc]

/-- For `z ∈ cs.parabolic J`, `((v * z)⁻¹ * w)_J = z⁻¹ * (v⁻¹ * w)_J`. -/
theorem leftParabolicPart_inv_mul_of_mem {J : Set B} (v w : W) {z : W}
    (hz : z ∈ cs.parabolic J) :
    cs.leftParabolicPart J ((v * z)⁻¹ * w) = z⁻¹ * cs.leftParabolicPart J (v⁻¹ * w) := by
  rw [show (v * z)⁻¹ * w = z⁻¹ * (v⁻¹ * w) by group]
  exact cs.leftParabolicPart_mul_left_of_mem (inv_mem hz)

/-- For `z ∈ cs.parabolic J`, `ʲ((v * z)⁻¹ * w) = ʲ(v⁻¹ * w)`. -/
theorem minimalRightCosetRep_inv_mul_of_mem {J : Set B} (v w : W) {z : W}
    (hz : z ∈ cs.parabolic J) :
    cs.minimalRightCosetRep J ((v * z)⁻¹ * w) = cs.minimalRightCosetRep J (v⁻¹ * w) := by
  rw [show (v * z)⁻¹ * w = z⁻¹ * (v⁻¹ * w) by group]
  exact cs.minimalRightCosetRep_mul_left_of_mem (inv_mem hz)

/-- **Parabolic gate distance formula**: for `z ∈ cs.parabolic J`, `d(v * z, w) =
ℓ(z⁻¹ * (v⁻¹ * w)_J) + ℓ(ʲ(v⁻¹ * w))`. -/
theorem natDist_mul_parabolic {J : Set B} (v w : W) {z : W} (hz : z ∈ cs.parabolic J) :
    cs.natDist (v * z) w =
      cs.length (z⁻¹ * cs.leftParabolicPart J (v⁻¹ * w)) +
        cs.length (cs.minimalRightCosetRep J (v⁻¹ * w)) := by
  rw [natDist_apply,
    ← cs.length_leftParabolicPart_add_length_minimalRightCosetRep J ((v * z)⁻¹ * w),
    cs.leftParabolicPart_inv_mul_of_mem v w hz, cs.minimalRightCosetRep_inv_mul_of_mem v w hz]

/-- The gate `v * (v⁻¹ * w)_J` in `v · W_J` lies on a minimal gallery from `v` to `w`. -/
theorem natDist_eq_add_leftParabolicPart (J : Set B) (v w : W) :
    cs.natDist v w =
      cs.natDist v (v * cs.leftParabolicPart J (v⁻¹ * w)) +
        cs.natDist (v * cs.leftParabolicPart J (v⁻¹ * w)) w := by
  rw [cs.natDist_mul_parabolic v w (cs.leftParabolicPart_mem J (v⁻¹ * w)), inv_mul_cancel,
    cs.length_one, zero_add, natDist_apply, natDist_apply, inv_mul_cancel_left,
    cs.length_leftParabolicPart_add_length_minimalRightCosetRep]

/-- **Geodesic criterion in a parabolic coset**: for `u ∈ cs.parabolic J`, `v * u` lies on a
minimal gallery between `v` and `w` iff `u` is a left weak prefix of `(v⁻¹ * w)_J`. -/
theorem natDist_eq_add_mul_parabolic_iff {J : Set B} {v w u : W} (hu : u ∈ cs.parabolic J) :
    cs.natDist v w = cs.natDist v (v * u) + cs.natDist (v * u) w ↔
      cs.length (cs.leftParabolicPart J (v⁻¹ * w)) =
        cs.length u + cs.length (u⁻¹ * cs.leftParabolicPart J (v⁻¹ * w)) := by
  rw [cs.natDist_mul_parabolic v w hu, natDist_apply, natDist_apply, inv_mul_cancel_left,
    ← cs.length_leftParabolicPart_add_length_minimalRightCosetRep J (v⁻¹ * w)]
  omega

end WeylAndNatDist

/-! ### Ronan's non-minimal gallery reflection separation lemma -/

section GallerySeparation

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma conj_injective_aux (x : W) : Function.Injective (fun t : W ↦ x * t * x⁻¹) :=
  fun _ _ h ↦ by simpa [mul_assoc] using congrArg (fun g ↦ x⁻¹ * g * x) h

/-- **Ronan's non-minimal gallery reflection separation lemma.** Whenever `v₁, v₂, w : W` satisfy
`cs.natDist v₁ w < cs.natDist v₁ v₂ + cs.natDist v₂ w`, there exists a reflection `r` of `cs` with
`cs.BruhatLT (v₁⁻¹ * w) (v₁⁻¹ * (r * w))` and `cs.BruhatLT (v₂⁻¹ * (r * w)) (v₂⁻¹ * w)`. -/
theorem exists_isReflection_bruhatLT_of_lt_add {v₁ v₂ w : W}
    (h : cs.natDist v₁ w < cs.natDist v₁ v₂ + cs.natDist v₂ w) :
    ∃ r : W, cs.IsReflection r ∧
      cs.BruhatLT (v₁⁻¹ * w) (v₁⁻¹ * (r * w)) ∧
      cs.natDist v₁ w < cs.natDist v₁ (r * w) ∧
      cs.BruhatLT (v₂⁻¹ * (r * w)) (v₂⁻¹ * w) ∧
      cs.natDist v₂ (r * w) < cs.natDist v₂ w := by
  let x := v₁⁻¹ * v₂; let z := v₂⁻¹ * w
  have hxz : x * z = v₁⁻¹ * w := by simp [x, z, mul_assoc]
  have hlen : cs.length (x * z) < cs.length x + cs.length z := by
    simpa only [natDist_apply, ← hxz] using h
  set A := cs.leftInversions x
  set C := (fun t' : W ↦ x * t' * x⁻¹) '' cs.leftInversions z
  have hCncard : C.ncard = cs.length z := by
    rw [Set.ncard_image_of_injective _ (conj_injective_aux x), cs.ncard_leftInversions]
  have hcocycle : cs.leftInversions (x * z) = symmDiff A C := cs.leftInversions_mul x z
  have hnonempty : (A ∩ C).Nonempty := by
    by_contra hemp
    have hdisj : Disjoint A C :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    have hcard := congrArg Set.ncard hcocycle
    rw [cs.ncard_leftInversions, hdisj.symmDiff_eq_sup,
      Set.ncard_union_eq hdisj (cs.finite_leftInversions x) ((cs.finite_leftInversions z).image _),
      cs.ncard_leftInversions, hCncard] at hcard
    omega
  obtain ⟨t, htA, ⟨t', ht'z, ht_eq⟩⟩ := hnonempty
  have ht' : cs.IsReflection t' := cs.isReflection_of_mem_leftInversions ht'z
  have ht : cs.IsReflection t := cs.isReflection_of_mem_leftInversions htA
  have hlt_z : cs.length (t' * z) < cs.length z := (cs.mem_leftInversions.mp ht'z).2
  have hstep_z : cs.BruhatStep (t' * z) z :=
    cs.bruhatStep_iff.mpr ⟨t', ht', by rw [← mul_assoc, ht'.mul_self, one_mul], hlt_z⟩
  have hb_z : cs.BruhatLT (t' * z) z :=
    cs.bruhatLT_iff.mpr ⟨hstep_z.bruhatLE, fun heq ↦ ne_of_lt hlt_z (congrArg cs.length heq)⟩
  have ht_not : t ∉ cs.leftInversions (x * z) := by
    rw [hcocycle, Set.mem_symmDiff]
    rintro (⟨-, hnotC⟩ | ⟨-, hnotA⟩); exacts [hnotC ⟨t', ht'z, ht_eq⟩, hnotA htA]
  have hstep_xz : cs.BruhatStep (x * z) (t * (x * z)) := by
    rcases cs.bruhatStep_or_bruhatStep_mul_left ht (x * z) with hstep | hstep
    exacts [hstep, absurd (cs.mem_leftInversions.mpr ⟨ht, hstep.length_lt⟩) ht_not]
  have hb_xz : cs.BruhatLT (x * z) (t * (x * z)) :=
    cs.bruhatLT_iff.mpr ⟨hstep_xz.bruhatLE,
      fun heq ↦ ne_of_lt hstep_xz.length_lt (congrArg cs.length heq)⟩
  have heq1 : v₁⁻¹ * (v₁ * t * v₁⁻¹ * w) = t * (x * z) := by rw [hxz]; group
  have heq2 : v₂⁻¹ * (v₁ * t * v₁⁻¹ * w) = t' * z := by rw [← ht_eq]; dsimp only [x, z]; group
  refine ⟨v₁ * t * v₁⁻¹, ht.conj v₁, ?_, ?_, heq2 ▸ hb_z, ?_⟩
  · rwa [← hxz, heq1]
  · rw [natDist_apply, natDist_apply, ← hxz, heq1]; exact hb_xz.length_lt
  · rw [natDist_apply, natDist_apply, heq2]; exact hb_z.length_lt

/-- **Parabolic gallery reflection separation lemma.** For `J : Set B` and `x, u, w₀ ∈ W_J`
satisfying `ℓ(x⁻¹ * w₀) < ℓ(x⁻¹ * u) + ℓ(u⁻¹ * w₀)`, there exists a reflection `r ∈ W_J` of `cs`
such that `cs.BruhatLT (x⁻¹ * w₀) (x⁻¹ * (r * w₀))` and `cs.BruhatLT (u⁻¹ * (r * w₀)) (u⁻¹ * w₀)`.
-/
theorem exists_mem_parabolic_isReflection_bruhatLT_of_lt_add {J : Set B} {x u w₀ : W}
    (hx : x ∈ cs.parabolic J) (hu : u ∈ cs.parabolic J) (hw₀ : w₀ ∈ cs.parabolic J)
    (h : cs.length (x⁻¹ * w₀) < cs.length (x⁻¹ * u) + cs.length (u⁻¹ * w₀)) :
    ∃ r ∈ cs.parabolic J, cs.IsReflection r ∧
      cs.BruhatLT (x⁻¹ * w₀) (x⁻¹ * (r * w₀)) ∧
      cs.length (x⁻¹ * w₀) < cs.length (x⁻¹ * (r * w₀)) ∧
      cs.BruhatLT (u⁻¹ * (r * w₀)) (u⁻¹ * w₀) ∧
      cs.length (u⁻¹ * (r * w₀)) < cs.length (u⁻¹ * w₀) := by
  have hJ : (cs.parabolicSystem J).natDist ⟨x, hx⟩ ⟨w₀, hw₀⟩ <
      (cs.parabolicSystem J).natDist ⟨x, hx⟩ ⟨u, hu⟩ +
        (cs.parabolicSystem J).natDist ⟨u, hu⟩ ⟨w₀, hw₀⟩ := by
    rw [natDist_apply, natDist_apply, natDist_apply, cs.parabolicSystem_length,
      cs.parabolicSystem_length, cs.parabolicSystem_length]; exact h
  obtain ⟨r', hr', hb₁, -, hb₂, -⟩ :=
    (cs.parabolicSystem J).exists_isReflection_bruhatLT_of_lt_add hJ
  have hr_amb : cs.IsReflection r'.1 := by
    obtain ⟨g, i, hg⟩ := hr'
    have hg_val := congrArg Subtype.val hg
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, cs.parabolicSystem_simple] at hg_val
    exact ⟨g.1, i.1, hg_val⟩
  have hb₁_amb : cs.BruhatLT (x⁻¹ * w₀) (x⁻¹ * (r'.1 * w₀)) := by
    rw [(cs.parabolicSystem J).bruhatLT_iff, cs.parabolicSystem_bruhatLE_iff, Ne,
      Subtype.ext_iff] at hb₁
    exact cs.bruhatLT_iff.mpr hb₁
  have hb₂_amb : cs.BruhatLT (u⁻¹ * (r'.1 * w₀)) (u⁻¹ * w₀) := by
    rw [(cs.parabolicSystem J).bruhatLT_iff, cs.parabolicSystem_bruhatLE_iff, Ne,
      Subtype.ext_iff] at hb₂
    exact cs.bruhatLT_iff.mpr hb₂
  exact ⟨r'.1, r'.2, hr_amb, hb₁_amb, hb₁_amb.length_lt, hb₂_amb, hb₂_amb.length_lt⟩

end GallerySeparation

/-! ### Muthiah–Orr relative length and simple-reflection recursion -/

section RelativeLength

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **Muthiah–Orr `v`-relative length** `ℓ_v(w) ∈ ℤ` of `w : W` relative to `v : W`, defined
via geometric root inversions `Φ(g)` by `|Φ(w) \ Φ(v)| - |Φ(w) ∩ Φ(v)|`. -/
noncomputable def relativeLength (v w : W) : ℤ :=
  ((cs.rootInversions w \ cs.rootInversions v).ncard : ℤ) -
    ((cs.rootInversions w ∩ cs.rootInversions v).ncard : ℤ)

theorem relativeLength_def (v w : W) :
    cs.relativeLength v w =
      ((cs.rootInversions w \ cs.rootInversions v).ncard : ℤ) -
        ((cs.rootInversions w ∩ cs.rootInversions v).ncard : ℤ) := (rfl)

@[simp] theorem relativeLength_one_left (w : W) : cs.relativeLength 1 w = cs.length w := by
  simp [relativeLength_def]

@[simp] theorem relativeLength_one_right (v : W) : cs.relativeLength v 1 = 0 := by
  simp [relativeLength_def]

@[simp] theorem relativeLength_self (v : W) : cs.relativeLength v v = -(cs.length v : ℤ) := by
  simp [relativeLength_def]

private lemma ncard_sdiff_sub_ncard_inter_eq {α : Type*} {A B : Set α} (hA : A.Finite) :
    ((A \ B).ncard : ℤ) - ((A ∩ B).ncard : ℤ) = (A.ncard : ℤ) - 2 * ((A ∩ B).ncard : ℤ) := by
  have hdisj : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
  have hadd : (A \ B).ncard + (A ∩ B).ncard = A.ncard := by
    rw [← Set.ncard_union_eq hdisj hA.sdiff (hA.inter_of_left B), Set.sdiff_union_inter]
  omega

/-- Equivalent expression for `cs.relativeLength v w` in terms of `cs.leftInversions`. -/
theorem relativeLength_eq_leftInversions (v w : W) :
    cs.relativeLength v w =
      ((cs.leftInversions w \ cs.leftInversions v).ncard : ℤ) -
        ((cs.leftInversions w ∩ cs.leftInversions v).ncard : ℤ) := by
  rw [relativeLength_def, ncard_sdiff_sub_ncard_inter_eq (cs.finite_rootInversions w),
    ncard_sdiff_sub_ncard_inter_eq (cs.finite_leftInversions w), cs.ncard_rootInversions,
    cs.ncard_leftInversions]
  have hinter : (cs.rootInversions w ∩ cs.rootInversions v).ncard =
      (cs.leftInversions w ∩ cs.leftInversions v).ncard := by
    refine Set.ncard_congr
      (fun β hβ ↦ (cs.reflectionOfPosRoot
        ⟨β, cs.rootInversions_subset_posGeometricRoots w hβ.1⟩ : W))
      (fun β hβ ↦ ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff w
          ⟨β, cs.rootInversions_subset_posGeometricRoots w hβ.1⟩).mpr hβ.1,
        (cs.mem_leftInversions_reflectionOfPosRoot_iff v
          ⟨β, cs.rootInversions_subset_posGeometricRoots w hβ.1⟩).mpr hβ.2⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val
        (cs.reflectionOfPosRoot.injective (Subtype.ext heq))) (fun t ht ↦ ?_)
    let β := cs.reflectionOfPosRoot.symm ⟨t, cs.isReflection_of_mem_leftInversions ht.1⟩
    have hβ : (cs.reflectionOfPosRoot β : W) = t := by simp [β]
    exact ⟨β.1, ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff w β).mp (hβ.symm ▸ ht.1),
      (cs.mem_leftInversions_reflectionOfPosRoot_iff v β).mp (hβ.symm ▸ ht.2)⟩, hβ⟩
  rw [hinter]

/-- **Simple-reflection recursion for `cs.relativeLength`.** Whenever
`cs.length v < cs.length (cs.simple i * v)`, we have
`cs.relativeLength (cs.simple i * v) w = cs.relativeLength v (cs.simple i * w) - 1` for all `w`. -/
theorem relativeLength_simple_mul_of_lt {v : W} {i : B}
    (hv : cs.length v < cs.length (cs.simple i * v)) (w : W) :
    cs.relativeLength (cs.simple i * v) w = cs.relativeLength v (cs.simple i * w) - 1 := by
  have hnot_v : ¬ cs.IsLeftDescent v i := fun hd ↦ by have := cs.isLeftDescent_iff.mp hd; omega
  let c : W → W := fun t ↦ cs.simple i * t * cs.simple i
  have hc_inv : ∀ t : W, c (c t) = t := fun t ↦ by simp [c, mul_assoc]
  have hc_inj : Function.Injective c := Function.LeftInverse.injective hc_inv
  have hsv_inv :
      cs.leftInversions (cs.simple i * v) = insert (cs.simple i) (c '' cs.leftInversions v) :=
    cs.leftInversions_simple_mul_of_not_isLeftDescent hnot_v
  have hsi_not_v : cs.simple i ∉ cs.leftInversions v := fun hm ↦
    hnot_v ((cs.isLeftInversion_simple_iff_isLeftDescent v i).mp (cs.mem_leftInversions.mp hm))
  rw [cs.relativeLength_eq_leftInversions, cs.relativeLength_eq_leftInversions,
    ncard_sdiff_sub_ncard_inter_eq (cs.finite_leftInversions w),
    ncard_sdiff_sub_ncard_inter_eq (cs.finite_leftInversions (cs.simple i * w)),
    cs.ncard_leftInversions, cs.ncard_leftInversions]
  by_cases hw : cs.IsLeftDescent w i
  · have hw_len := cs.isLeftDescent_iff.mp hw
    have hw_inv : cs.leftInversions w =
        insert (cs.simple i) (c '' cs.leftInversions (cs.simple i * w)) :=
      cs.leftInversions_simple_mul_of_isLeftDescent hw
    have hsi_not_csw : cs.simple i ∉ c '' cs.leftInversions (cs.simple i * w) :=
      cs.simple_notMem_image_leftInversions_of_not_isLeftDescent
        (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hw)
    have hinter_eq : cs.leftInversions w ∩ cs.leftInversions (cs.simple i * v) =
        insert (cs.simple i)
          (c '' (cs.leftInversions (cs.simple i * w) ∩ cs.leftInversions v)) := by
      rw [hw_inv, hsv_inv]; ext t; constructor
      · rintro ⟨ht₁ | ⟨u, huw, rfl⟩, ht₂⟩
        · exact Or.inl ht₁
        · rcases ht₂ with hcs | ⟨z, hzv, hzu⟩
          exacts [Or.inl hcs, Or.inr ⟨u, ⟨huw, hc_inj hzu ▸ hzv⟩, rfl⟩]
      · rintro (rfl | ⟨u, ⟨huw, huv⟩, rfl⟩)
        exacts [⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr ⟨u, huw, rfl⟩, Or.inr ⟨u, huv, rfl⟩⟩]
    have hfin_inter :
        (c '' (cs.leftInversions (cs.simple i * w) ∩ cs.leftInversions v)).Finite :=
      ((cs.finite_leftInversions (cs.simple i * w)).inter_of_left _).image c
    have hnot_mem_inter :
        cs.simple i ∉ c '' (cs.leftInversions (cs.simple i * w) ∩ cs.leftInversions v) :=
      fun hm ↦ hsi_not_csw (Set.image_mono Set.inter_subset_left hm)
    rw [hinter_eq, Set.ncard_insert_of_notMem hnot_mem_inter hfin_inter,
      Set.ncard_image_of_injective _ hc_inj]
    omega
  · have hw_len := cs.not_isLeftDescent_iff.mp hw
    have hsw_inv : cs.leftInversions (cs.simple i * w) =
        insert (cs.simple i) (c '' cs.leftInversions w) :=
      cs.leftInversions_simple_mul_of_not_isLeftDescent hw
    have hsi_not_w : cs.simple i ∉ cs.leftInversions w := fun hm ↦
      hw ((cs.isLeftInversion_simple_iff_isLeftDescent w i).mp (cs.mem_leftInversions.mp hm))
    have hc_inter : c '' (cs.leftInversions w ∩ cs.leftInversions (cs.simple i * v)) =
        cs.leftInversions (cs.simple i * w) ∩ cs.leftInversions v := by
      rw [hsw_inv, Set.insert_inter_of_notMem hsi_not_v]; ext t; constructor
      · rintro ⟨u, ⟨huw, husv⟩, rfl⟩
        rw [hsv_inv] at husv
        rcases husv with rfl | ⟨z, hzv, hzu⟩
        · exact absurd huw hsi_not_w
        · have hcz : z = c u := by rw [← hzu, hc_inv]
          exact ⟨⟨u, huw, rfl⟩, hcz ▸ hzv⟩
      · rintro ⟨⟨u, huw, rfl⟩, hcv⟩
        exact ⟨u, ⟨huw, hsv_inv ▸ Or.inr ⟨c u, hcv, hc_inv u⟩⟩, rfl⟩
    rw [← hc_inter, Set.ncard_image_of_injective _ hc_inj]; omega

/-- Dual simple-reflection recursion: if `cs.length (cs.simple i * v) < cs.length v`, then
`cs.relativeLength (cs.simple i * v) w = cs.relativeLength v (cs.simple i * w) + 1`. -/
theorem relativeLength_simple_mul_of_gt {v : W} {i : B}
    (hv : cs.length (cs.simple i * v) < cs.length v) (w : W) :
    cs.relativeLength (cs.simple i * v) w = cs.relativeLength v (cs.simple i * w) + 1 := by
  have hlt : cs.length (cs.simple i * v) < cs.length (cs.simple i * (cs.simple i * v)) := by
    rwa [cs.simple_mul_simple_cancel_left]
  have hrec := cs.relativeLength_simple_mul_of_lt hlt (cs.simple i * w)
  rw [cs.simple_mul_simple_cancel_left, cs.simple_mul_simple_cancel_left] at hrec; omega

/-- **Closed-form identity for Muthiah–Orr relative length**: for all `v, w : W`,
`cs.relativeLength v w = (cs.length (v⁻¹ * w) : ℤ) - (cs.length v : ℤ)`, proved by induction on a
reduced word for `v`. -/
theorem relativeLength_eq (v w : W) :
    cs.relativeLength v w = (cs.length (v⁻¹ * w) : ℤ) - (cs.length v : ℤ) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  induction ω generalizing w with
  | nil => simp
  | cons i τ ih =>
    have hτ : cs.IsReduced τ := by simpa using hω.drop 1
    have hlen_cons : cs.length (cs.simple i * cs.wordProd τ) = cs.length (cs.wordProd τ) + 1 := by
      rw [← cs.wordProd_cons, hω.eq, hτ.eq, List.length_cons]
    rw [cs.wordProd_cons, cs.relativeLength_simple_mul_of_lt (by omega) w,
      ih (cs.simple i * w) hτ, hlen_cons,
      show (cs.wordProd τ)⁻¹ * (cs.simple i * w) = (cs.simple i * cs.wordProd τ)⁻¹ * w by
        rw [mul_inv_rev, cs.inv_simple, mul_assoc]]
    omega

/-- Expression of `cs.relativeLength v w` in terms of `cs.natDist v w`. -/
theorem relativeLength_eq_natDist_sub_length (v w : W) :
    cs.relativeLength v w = (cs.natDist v w : ℤ) - (cs.length v : ℤ) := cs.relativeLength_eq v w

/-- **Difference cancellation for `cs.relativeLength`**: subtracting `cs.relativeLength v` at two
elements cancels the `-ℓ(v)` shift. -/
theorem relativeLength_sub_relativeLength (v w₁ w₂ : W) :
    cs.relativeLength v w₁ - cs.relativeLength v w₂ =
      (cs.length (v⁻¹ * w₁) : ℤ) - (cs.length (v⁻¹ * w₂) : ℤ) := by
  rw [cs.relativeLength_eq, cs.relativeLength_eq]; ring

end RelativeLength

/-! ### Relative Bruhat order, order isomorphism, wall-side criterion, and gradedness -/

section RelativeBruhatOrder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- One step up in the **`v`-relative Bruhat graph** on `W`: `w₂ = w₁ * r` for some reflection `r`
of `cs` with `cs.relativeLength v w₁ < cs.relativeLength v w₂`. -/
def RelativeBruhatStep (v w₁ w₂ : W) : Prop :=
  (∃ r : W, cs.IsReflection r ∧ w₂ = w₁ * r) ∧ cs.relativeLength v w₁ < cs.relativeLength v w₂

theorem relativeBruhatStep_def (v w₁ w₂ : W) :
    cs.RelativeBruhatStep v w₁ w₂ =
      ((∃ r : W, cs.IsReflection r ∧ w₂ = w₁ * r) ∧
        cs.relativeLength v w₁ < cs.relativeLength v w₂) := (rfl)

@[grind =] theorem relativeBruhatStep_iff {v w₁ w₂ : W} :
    cs.RelativeBruhatStep v w₁ w₂ ↔
      (∃ r : W, cs.IsReflection r ∧ w₂ = w₁ * r) ∧
        cs.relativeLength v w₁ < cs.relativeLength v w₂ := Iff.rfl

/-- The **`v`-relative Bruhat order** `w₁ ≤_v w₂` on `W` (`ReflTransGen (RelativeBruhatStep v)`). -/
def RelativeBruhatLE (v : W) : W → W → Prop := Relation.ReflTransGen (cs.RelativeBruhatStep v)

theorem relativeBruhatLE_def (v w₁ w₂ : W) :
    cs.RelativeBruhatLE v w₁ w₂ = Relation.ReflTransGen (cs.RelativeBruhatStep v) w₁ w₂ := (rfl)

/-- The **strict `v`-relative Bruhat order** `w₁ <_v w₂` on `W` (`TransGen`). -/
def RelativeBruhatLT (v : W) : W → W → Prop := Relation.TransGen (cs.RelativeBruhatStep v)

theorem relativeBruhatLT_def (v w₁ w₂ : W) :
    cs.RelativeBruhatLT v w₁ w₂ = Relation.TransGen (cs.RelativeBruhatStep v) w₁ w₂ := (rfl)

/-- Left translation by `v⁻¹` intertwines `cs.RelativeBruhatStep v` with `cs.BruhatStep`. -/
theorem relativeBruhatStep_iff_bruhatStep {v w₁ w₂ : W} :
    cs.RelativeBruhatStep v w₁ w₂ ↔ cs.BruhatStep (v⁻¹ * w₁) (v⁻¹ * w₂) := by
  rw [cs.relativeBruhatStep_iff, cs.bruhatStep_iff, cs.relativeLength_eq, cs.relativeLength_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨r, hr, rfl⟩, hlt⟩
    refine ⟨(v⁻¹ * w₁) * r * (v⁻¹ * w₁)⁻¹, hr.conj (v⁻¹ * w₁), ?_, by omega⟩; group
  · rintro ⟨t, ht, hmul, hlt⟩
    refine ⟨⟨(w₁⁻¹ * v) * t * (w₁⁻¹ * v)⁻¹, ht.conj (w₁⁻¹ * v), ?_⟩, by omega⟩
    have hmul' : w₂ = v * (t * (v⁻¹ * w₁)) := by rw [← hmul, mul_inv_cancel_left]
    rw [hmul']; group

/-- **Characterization of `cs.RelativeBruhatLE v` via strong Bruhat order**: `w₁ ≤_v w₂` holds iff
`v⁻¹ * w₁ ≤ v⁻¹ * w₂` in `cs.BruhatLE`. -/
theorem relativeBruhatLE_iff_bruhatLE {v w₁ w₂ : W} :
    cs.RelativeBruhatLE v w₁ w₂ ↔ cs.BruhatLE (v⁻¹ * w₁) (v⁻¹ * w₂) := by
  rw [relativeBruhatLE_def, cs.bruhatLE_iff_reflTransGen]
  refine ⟨fun h ↦ Relation.ReflTransGen.lift (v⁻¹ * ·)
    (fun _ _ hs ↦ cs.relativeBruhatStep_iff_bruhatStep.mp hs) w₁ w₂ h, fun h ↦ ?_⟩
  have hlift := Relation.ReflTransGen.lift (v * ·)
    (fun a b hs ↦ (cs.relativeBruhatStep_iff_bruhatStep (v := v)).mpr
      (by simpa only [inv_mul_cancel_left] using hs)) (v⁻¹ * w₁) (v⁻¹ * w₂) h
  simpa only [Function.onFun, mul_inv_cancel_left] using hlift

private lemma transGen_bruhatStep_iff_bruhatLT {a b : W} :
    Relation.TransGen cs.BruhatStep a b ↔ cs.BruhatLT a b := by
  rw [cs.bruhatLT_iff, cs.bruhatLE_iff_reflTransGen]
  refine ⟨fun h ↦ ⟨h.to_reflTransGen, ?_⟩, fun ⟨hle, hne⟩ ↦ ?_⟩
  · have hlt : cs.length a < cs.length b := by
      induction h with
      | single hs => exact hs.length_lt
      | tail _ hs ih => exact ih.trans hs.length_lt
    exact fun heq ↦ ne_of_lt hlt (congrArg cs.length heq)
  · rcases Relation.ReflTransGen.cases_head hle with rfl | ⟨c, hac, hcb⟩
    exacts [absurd rfl hne, Relation.TransGen.head' hac hcb]

/-- **Characterization of `cs.RelativeBruhatLT v` via strong Bruhat order**: `w₁ <_v w₂` holds iff
`v⁻¹ * w₁ < v⁻¹ * w₂` in `cs.BruhatLT`. -/
theorem relativeBruhatLT_iff_bruhatLT {v w₁ w₂ : W} :
    cs.RelativeBruhatLT v w₁ w₂ ↔ cs.BruhatLT (v⁻¹ * w₁) (v⁻¹ * w₂) := by
  rw [relativeBruhatLT_def, ← transGen_bruhatStep_iff_bruhatLT]
  refine ⟨fun h ↦ Relation.TransGen.lift (v⁻¹ * ·)
    (fun _ _ hs ↦ cs.relativeBruhatStep_iff_bruhatStep.mp hs) w₁ w₂ h, fun h ↦ ?_⟩
  have hlift := Relation.TransGen.lift (v * ·)
    (fun a b hs ↦ (cs.relativeBruhatStep_iff_bruhatStep (v := v)).mpr
      (by simpa only [inv_mul_cancel_left] using hs)) (v⁻¹ * w₁) (v⁻¹ * w₂) h
  simpa only [Function.onFun, mul_inv_cancel_left] using hlift

/-- `cs.RelativeBruhatLT v w₁ w₂` holds iff `cs.RelativeBruhatLE v w₁ w₂` and `w₁ ≠ w₂`. -/
theorem relativeBruhatLT_iff_le_and_ne {v w₁ w₂ : W} :
    cs.RelativeBruhatLT v w₁ w₂ ↔ cs.RelativeBruhatLE v w₁ w₂ ∧ w₁ ≠ w₂ := by
  rw [cs.relativeBruhatLT_iff_bruhatLT, cs.bruhatLT_iff, cs.relativeBruhatLE_iff_bruhatLE,
    Ne, mul_right_inj]

@[simp] theorem relativeBruhatLE_one_iff {w₁ w₂ : W} :
    cs.RelativeBruhatLE 1 w₁ w₂ ↔ cs.BruhatLE w₁ w₂ := by simp [cs.relativeBruhatLE_iff_bruhatLE]

@[simp] theorem relativeBruhatLT_one_iff {w₁ w₂ : W} :
    cs.RelativeBruhatLT 1 w₁ w₂ ↔ cs.BruhatLT w₁ w₂ := by simp [cs.relativeBruhatLT_iff_bruhatLT]

@[refl] theorem relativeBruhatLE_refl (v w : W) : cs.RelativeBruhatLE v w w :=
  Relation.ReflTransGen.refl

section DotLemmas

variable {cs}

/-- Transitivity of `cs.RelativeBruhatLE v`. -/
@[trans] theorem RelativeBruhatLE.trans {v w₁ w₂ w₃ : W}
    (h₁ : cs.RelativeBruhatLE v w₁ w₂) (h₂ : cs.RelativeBruhatLE v w₂ w₃) :
    cs.RelativeBruhatLE v w₁ w₃ := Relation.ReflTransGen.trans h₁ h₂

/-- Antisymmetry of `cs.RelativeBruhatLE v`. -/
theorem RelativeBruhatLE.antisymm {v w₁ w₂ : W}
    (h₁ : cs.RelativeBruhatLE v w₁ w₂) (h₂ : cs.RelativeBruhatLE v w₂ w₁) : w₁ = w₂ :=
  mul_left_cancel ((cs.relativeBruhatLE_iff_bruhatLE.mp h₁).antisymm
    (cs.relativeBruhatLE_iff_bruhatLE.mp h₂))

/-- Monotonicity of `cs.relativeLength v` along `cs.RelativeBruhatLE v`. -/
theorem RelativeBruhatLE.relativeLength_le {v w₁ w₂ : W}
    (h : cs.RelativeBruhatLE v w₁ w₂) : cs.relativeLength v w₁ ≤ cs.relativeLength v w₂ := by
  have hlen := (cs.relativeBruhatLE_iff_bruhatLE.mp h).length_le
  rw [cs.relativeLength_eq, cs.relativeLength_eq]; omega

/-- Strict monotonicity of `cs.relativeLength v` along `cs.RelativeBruhatLT v`. -/
theorem RelativeBruhatLT.relativeLength_lt {v w₁ w₂ : W}
    (h : cs.RelativeBruhatLT v w₁ w₂) : cs.relativeLength v w₁ < cs.relativeLength v w₂ := by
  have hlen := (cs.relativeBruhatLT_iff_bruhatLT.mp h).length_lt
  rw [cs.relativeLength_eq, cs.relativeLength_eq]; omega

/-- Strict monotonicity of `cs.relativeLength v` for distinct comparable elements. -/
theorem RelativeBruhatLE.relativeLength_lt_of_ne {v w₁ w₂ : W}
    (h : cs.RelativeBruhatLE v w₁ w₂) (hne : w₁ ≠ w₂) :
    cs.relativeLength v w₁ < cs.relativeLength v w₂ :=
  (cs.relativeBruhatLT_iff_le_and_ne.mpr ⟨h, hne⟩).relativeLength_lt

/-- `cs.RelativeBruhatLT v` implies `cs.RelativeBruhatLE v`. -/
theorem RelativeBruhatLT.relativeBruhatLE {v w₁ w₂ : W}
    (h : cs.RelativeBruhatLT v w₁ w₂) : cs.RelativeBruhatLE v w₁ w₂ :=
  (cs.relativeBruhatLT_iff_le_and_ne.mp h).1

/-- `cs.RelativeBruhatLT v` implies inequality. -/
theorem RelativeBruhatLT.ne {v w₁ w₂ : W}
    (h : cs.RelativeBruhatLT v w₁ w₂) : w₁ ≠ w₂ := (cs.relativeBruhatLT_iff_le_and_ne.mp h).2

end DotLemmas

@[simp] theorem not_relativeBruhatLT_self (v w : W) : ¬ cs.RelativeBruhatLT v w w :=
  fun h ↦ h.ne rfl

/-- The base element `v` is the least element of `(W, cs.RelativeBruhatLE v)`. -/
theorem self_relativeBruhatLE (v w : W) : cs.RelativeBruhatLE v v w := by
  rw [cs.relativeBruhatLE_iff_bruhatLE, inv_mul_cancel]; exact cs.one_bruhatLE (v⁻¹ * w)

@[simp] theorem relativeBruhatLE_self_iff {v w : W} : cs.RelativeBruhatLE v w v ↔ w = v :=
  ⟨fun h ↦ h.antisymm (cs.self_relativeBruhatLE v w), fun h ↦ h ▸ cs.relativeBruhatLE_refl v v⟩

@[simp] theorem not_relativeBruhatLT_self_right (v w : W) : ¬ cs.RelativeBruhatLT v w v :=
  fun h ↦ h.ne (cs.relativeBruhatLE_self_iff.mp h.relativeBruhatLE)

/-- The **`v`-relative Bruhat partial order** on `W` packaged as a `PartialOrder W`. -/
@[instance_reducible]
def relativeBruhatPartialOrder (v : W) : PartialOrder W where
  le := cs.RelativeBruhatLE v
  lt := cs.RelativeBruhatLT v
  le_refl := cs.relativeBruhatLE_refl v
  le_trans _ _ _ := RelativeBruhatLE.trans
  lt_iff_le_not_ge w₁ w₂ := by
    rw [cs.relativeBruhatLT_iff_le_and_ne]
    exact ⟨fun ⟨h₁, hne⟩ ↦ ⟨h₁, fun h₂ ↦ hne (h₁.antisymm h₂)⟩,
      fun ⟨h₁, hnot⟩ ↦ ⟨h₁, fun heq ↦ hnot (heq ▸ cs.relativeBruhatLE_refl v w₁)⟩⟩
  le_antisymm _ _ := RelativeBruhatLE.antisymm

@[simp] theorem relativeBruhatPartialOrder_le (v : W) :
    (cs.relativeBruhatPartialOrder v).le = cs.RelativeBruhatLE v := (rfl)

@[simp] theorem relativeBruhatPartialOrder_lt (v : W) :
    (cs.relativeBruhatPartialOrder v).lt = cs.RelativeBruhatLT v := (rfl)

/-- **Order isomorphism** between `(W, ≤_v)` and `(W, ≤_B)` given by `w ↦ v⁻¹ * w`. -/
def relativeBruhatOrderIso (v : W) :
    @OrderIso W W (cs.relativeBruhatPartialOrder v).toLE cs.bruhatPartialOrder.toLE where
  toFun := (v⁻¹ * ·)
  invFun := (v * ·)
  left_inv w := mul_inv_cancel_left v w
  right_inv u := inv_mul_cancel_left v u
  map_rel_iff' := by
    rw [cs.bruhatPartialOrder_le, cs.relativeBruhatPartialOrder_le]
    exact cs.relativeBruhatLE_iff_bruhatLE.symm

@[simp] theorem relativeBruhatOrderIso_apply (v w : W) :
    cs.relativeBruhatOrderIso v w = v⁻¹ * w := (rfl)

@[simp] theorem relativeBruhatOrderIso_symm_apply (v u : W) :
    RelIso.symm (cs.relativeBruhatOrderIso v) u = v * u := (rfl)

/-- Bundled strict monotonicity of `cs.relativeLength v` on `cs.relativeBruhatPartialOrder v`. -/
theorem strictMono_relativeLength (v : W) :
    @StrictMono W ℤ (cs.relativeBruhatPartialOrder v).toPreorder inferInstance
      (cs.relativeLength v) := fun _ _ h ↦ h.relativeLength_lt

private lemma mem_negGeometricRoots_iff_not_mem_posGeometricRoots {β : B →₀ ℝ}
    (hβ : β ∈ cs.geometricRoots) : β ∈ cs.negGeometricRoots ↔ β ∉ cs.posGeometricRoots :=
  ⟨fun hn hp ↦ (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hβ).mp hp hn,
    fun hnp ↦ Classical.byContradiction fun hnn ↦
      hnp ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hβ).mpr hnn)⟩

/-- **Strong Bruhat positive wall criterion**: for `β : cs.posGeometricRoots` with reflection
`t = cs.reflectionOfPosRoot β`, `w <_B t * w` iff `ρ(w⁻¹)(β) ∈ Φ⁺`. -/
theorem bruhatLT_reflectionOfPosRoot_mul_iff (w : W) (β : cs.posGeometricRoots) :
    cs.BruhatLT w ((cs.reflectionOfPosRoot β : W) * w) ↔
      cs.geometricRepresentation w⁻¹ β.1 ∈ cs.posGeometricRoots := by
  set t : W := (cs.reflectionOfPosRoot β : W)
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot β).2
  have hroot : cs.geometricRepresentation w⁻¹ β.1 ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
      (cs.posGeometricRoots_subset_geometricRoots β.2)
  rw [cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot]
  have hmem : cs.geometricRepresentation w⁻¹ β.1 ∈ cs.negGeometricRoots ↔
      t ∈ cs.leftInversions w := by
    rw [cs.mem_leftInversions_reflectionOfPosRoot_iff, cs.mem_rootInversions, and_iff_right β.2]
  rw [hmem, cs.mem_leftInversions]
  refine ⟨fun hlt hinv ↦ lt_asymm hlt.length_lt hinv.2, fun hnot ↦ ?_⟩
  rcases cs.bruhatStep_or_bruhatStep_mul_left ht w with hstep | hstep
  · exact cs.bruhatLT_iff.mpr ⟨hstep.bruhatLE,
      fun heq ↦ ne_of_lt hstep.length_lt (congrArg cs.length heq)⟩
  · exact absurd ⟨ht, hstep.length_lt⟩ hnot

/-- **Strong Bruhat negative wall criterion**: `t * w <_B w` iff `ρ(w⁻¹)(β) ∈ Φ⁻`. -/
theorem reflectionOfPosRoot_mul_bruhatLT_iff (w : W) (β : cs.posGeometricRoots) :
    cs.BruhatLT ((cs.reflectionOfPosRoot β : W) * w) w ↔
      cs.geometricRepresentation w⁻¹ β.1 ∈ cs.negGeometricRoots := by
  set t : W := (cs.reflectionOfPosRoot β : W)
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot β).2
  have hmem : cs.geometricRepresentation w⁻¹ β.1 ∈ cs.negGeometricRoots ↔
      t ∈ cs.leftInversions w := by
    rw [cs.mem_leftInversions_reflectionOfPosRoot_iff, cs.mem_rootInversions, and_iff_right β.2]
  rw [hmem, cs.mem_leftInversions]
  refine ⟨fun hlt ↦ ⟨ht, hlt.length_lt⟩, fun hinv ↦ ?_⟩
  have hstep : cs.BruhatStep (t * w) w :=
    cs.bruhatStep_iff.mpr ⟨t, ht, by rw [← mul_assoc, ht.mul_self, one_mul], hinv.2⟩
  exact cs.bruhatLT_iff.mpr ⟨hstep.bruhatLE, fun heq ↦ ne_of_lt hinv.2 (congrArg cs.length heq)⟩

/-- **Wall-side criterion for `cs.RelativeBruhatLT`**: for `β : cs.posGeometricRoots` with
reflection `t = (cs.reflectionOfPosRoot β : W)`, `w <_v t * w` holds iff `w` and `v` lie on the
same side of `H_β` (`ρ(w⁻¹)(β) ∈ Φ⁺ ↔ ρ(v⁻¹)(β) ∈ Φ⁺`). -/
theorem relativeBruhatLT_reflectionOfPosRoot_mul_iff (v w : W) (β : cs.posGeometricRoots) :
    cs.RelativeBruhatLT v w ((cs.reflectionOfPosRoot β : W) * w) ↔
      (cs.geometricRepresentation w⁻¹ β.1 ∈ cs.posGeometricRoots ↔
        cs.geometricRepresentation v⁻¹ β.1 ∈ cs.posGeometricRoots) := by
  rw [cs.relativeBruhatLT_iff_bruhatLT]
  have hβ_root : β.1 ∈ cs.geometricRoots := cs.posGeometricRoots_subset_geometricRoots β.2
  obtain ⟨g, i, hgi⟩ := cs.mem_geometricRoots.mp hβ_root
  have ht_eq : (cs.reflectionOfPosRoot β : W) = g * cs.simple i * g⁻¹ :=
    cs.reflectionOfPosRoot_coe_of_eq hgi
  set γ := cs.geometricRepresentation v⁻¹ β.1
  have hγ_eq : cs.geometricRepresentation (v⁻¹ * g) (Finsupp.single i 1) = γ := by
    simp [γ, map_mul, hgi]
  have hγ_root : γ ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff v⁻¹).mpr hβ_root
  have hact_wv : cs.geometricRepresentation (v⁻¹ * w)⁻¹ γ =
      cs.geometricRepresentation w⁻¹ β.1 := by simp [γ, mul_inv_rev, map_mul]
  rcases cs.pos_or_neg_of_mem_geometricRoots hγ_root with hpos | hneg
  · have hγ_pos : γ ∈ cs.posGeometricRoots := cs.mem_posGeometricRoots.mpr ⟨hγ_root, hpos⟩
    let γ' : cs.posGeometricRoots := ⟨γ, hγ_pos⟩
    have hrefl : (cs.reflectionOfPosRoot γ' : W) = (v⁻¹ * g) * cs.simple i * (v⁻¹ * g)⁻¹ :=
      cs.reflectionOfPosRoot_coe_of_eq hγ_eq
    have hmul : v⁻¹ * ((cs.reflectionOfPosRoot β : W) * w) =
        (cs.reflectionOfPosRoot γ' : W) * (v⁻¹ * w) := by rw [ht_eq, hrefl]; group
    rw [hmul, cs.bruhatLT_reflectionOfPosRoot_mul_iff, hact_wv]
    exact ⟨fun hw ↦ ⟨fun _ ↦ hγ_pos, fun _ ↦ hw⟩, fun hiff ↦ hiff.mpr hγ_pos⟩
  · have hγ_not_pos : γ ∉ cs.posGeometricRoots :=
      fun hp ↦ lt_asymm (cs.mem_posGeometricRoots.mp hp).2 hneg
    have hmγ_pos : -γ ∈ cs.posGeometricRoots :=
      cs.neg_mem_posGeometricRoots_iff.mpr (cs.mem_negGeometricRoots.mpr ⟨hγ_root, hneg⟩)
    let γ' : cs.posGeometricRoots := ⟨-γ, hmγ_pos⟩
    have hmγ_eq :
        cs.geometricRepresentation (v⁻¹ * g * cs.simple i) (Finsupp.single i 1) = -γ := by
      rw [cs.geometricRepresentation_mul_simple_single, hγ_eq]
    have hrefl : (cs.reflectionOfPosRoot γ' : W) = (v⁻¹ * g) * cs.simple i * (v⁻¹ * g)⁻¹ := by
      rw [cs.reflectionOfPosRoot_coe_of_eq hmγ_eq]; simp [mul_assoc]
    have hmul : v⁻¹ * ((cs.reflectionOfPosRoot β : W) * w) =
        (cs.reflectionOfPosRoot γ' : W) * (v⁻¹ * w) := by rw [ht_eq, hrefl]; group
    have hw_root : cs.geometricRepresentation w⁻¹ β.1 ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ_root
    rw [hmul, cs.bruhatLT_reflectionOfPosRoot_mul_iff, show γ'.1 = -γ from rfl, map_neg, hact_wv,
      cs.neg_mem_posGeometricRoots_iff, mem_negGeometricRoots_iff_not_mem_posGeometricRoots cs
        hw_root]
    exact ⟨fun hnw ↦ ⟨fun hw ↦ absurd hw hnw, fun hv ↦ absurd hv hγ_not_pos⟩,
      fun hiff hw ↦ hγ_not_pos (hiff.mp hw)⟩

/-- **Dual wall-side criterion for `cs.RelativeBruhatLT`**: `t * w <_v w` holds iff `w` and `v` lie
on opposite sides of `H_β` (`ρ(w⁻¹)(β) ∈ Φ⁺ ↔ ρ(v⁻¹)(β) ∈ Φ⁻`). -/
theorem reflectionOfPosRoot_mul_relativeBruhatLT_iff (v w : W) (β : cs.posGeometricRoots) :
    cs.RelativeBruhatLT v ((cs.reflectionOfPosRoot β : W) * w) w ↔
      (cs.geometricRepresentation w⁻¹ β.1 ∈ cs.posGeometricRoots ↔
        cs.geometricRepresentation v⁻¹ β.1 ∈ cs.negGeometricRoots) := by
  set t : W := (cs.reflectionOfPosRoot β : W)
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot β).2
  have hβ_root : β.1 ∈ cs.geometricRoots := cs.posGeometricRoots_subset_geometricRoots β.2
  have htw : w = t * (t * w) := by rw [← mul_assoc, ht.mul_self, one_mul]
  nth_rw 2 [htw]
  rw [cs.relativeBruhatLT_reflectionOfPosRoot_mul_iff v (t * w) β]
  have htβ : cs.geometricRepresentation t β.1 = -β.1 := by
    rw [cs.geometricRepresentation_reflectionOfPosRoot_apply,
      cs.geometricForm_self_of_mem_geometricRoots hβ_root]; module
  have hact : cs.geometricRepresentation (t * w)⁻¹ β.1 =
      -cs.geometricRepresentation w⁻¹ β.1 := by simp [mul_inv_rev, ht.inv, map_mul, htβ]
  have hw_root : cs.geometricRepresentation w⁻¹ β.1 ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ_root
  have hv_root : cs.geometricRepresentation v⁻¹ β.1 ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff v⁻¹).mpr hβ_root
  rw [hact, cs.neg_mem_posGeometricRoots_iff,
    mem_negGeometricRoots_iff_not_mem_posGeometricRoots cs hw_root,
    cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hv_root]
  tauto

/-- The closed `v`-relative Bruhat interval `[w₁, w₂]_v = {z : W | w₁ ≤_v z ∧ z ≤_v w₂}`. -/
def relativeBruhatInterval (v w₁ w₂ : W) : Set W :=
  {z : W | cs.RelativeBruhatLE v w₁ z ∧ cs.RelativeBruhatLE v z w₂}

theorem relativeBruhatInterval_def (v w₁ w₂ : W) :
    cs.relativeBruhatInterval v w₁ w₂ =
      {z : W | cs.RelativeBruhatLE v w₁ z ∧ cs.RelativeBruhatLE v z w₂} := (rfl)

@[simp, grind =] theorem mem_relativeBruhatInterval {v w₁ w₂ z : W} :
    z ∈ cs.relativeBruhatInterval v w₁ w₂ ↔
      cs.RelativeBruhatLE v w₁ z ∧ cs.RelativeBruhatLE v z w₂ := Iff.rfl

/-- Every closed `v`-relative Bruhat interval `[w₁, w₂]_v` is finite unconditionally. -/
theorem finite_relativeBruhatInterval (v w₁ w₂ : W) :
    (cs.relativeBruhatInterval v w₁ w₂).Finite := by
  have hfin : ((v * ·) '' cs.bruhatInterval (v⁻¹ * w₁) (v⁻¹ * w₂)).Finite :=
    ((cs.finite_bruhatInterval_lower (v⁻¹ * w₂)).subset
      fun _ hx ↦ (cs.mem_bruhatInterval.mp hx).2).image (v * ·)
  refine hfin.subset fun z hz ↦ ⟨v⁻¹ * z, ?_, mul_inv_cancel_left v z⟩
  rw [cs.mem_relativeBruhatInterval, cs.relativeBruhatLE_iff_bruhatLE,
    cs.relativeBruhatLE_iff_bruhatLE] at hz
  exact cs.mem_bruhatInterval.mpr hz

/-- **Graded covering characterization for `(W, ≤_v)`**: `w₂` covers `w₁` in
`cs.relativeBruhatPartialOrder v` iff `w₁ ≤_v w₂` and `cs.relativeLength v w₂ -
cs.relativeLength v w₁ = 1`. -/
theorem relativeBruhat_covBy_iff {v w₁ w₂ : W} :
    @CovBy W (cs.relativeBruhatPartialOrder v).toLT w₁ w₂ ↔
      cs.RelativeBruhatLE v w₁ w₂ ∧ cs.relativeLength v w₂ - cs.relativeLength v w₁ = 1 := by
  have hcov : @CovBy W (cs.relativeBruhatPartialOrder v).toLT w₁ w₂ ↔
      @CovBy W cs.bruhatPartialOrder.toLT (v⁻¹ * w₁) (v⁻¹ * w₂) := by
    constructor
    · rintro ⟨hlt, hnone⟩
      refine ⟨cs.bruhatLT_iff_bruhatPartialOrder_lt.mp
        (cs.relativeBruhatLT_iff_bruhatLT.mp hlt), fun u hu₁ hu₂ ↦ hnone (c := v * u) ?_ ?_⟩
      · rw [cs.relativeBruhatPartialOrder_lt, cs.relativeBruhatLT_iff_bruhatLT, inv_mul_cancel_left]
        exact cs.bruhatLT_iff_bruhatPartialOrder_lt.mpr hu₁
      · rw [cs.relativeBruhatPartialOrder_lt, cs.relativeBruhatLT_iff_bruhatLT, inv_mul_cancel_left]
        exact cs.bruhatLT_iff_bruhatPartialOrder_lt.mpr hu₂
    · rintro ⟨hlt, hnone⟩
      refine ⟨cs.relativeBruhatLT_iff_bruhatLT.mpr
        (cs.bruhatLT_iff_bruhatPartialOrder_lt.mpr hlt), fun z hz₁ hz₂ ↦ hnone (c := v⁻¹ * z)
          (cs.bruhatLT_iff_bruhatPartialOrder_lt.mp (cs.relativeBruhatLT_iff_bruhatLT.mp hz₁))
          (cs.bruhatLT_iff_bruhatPartialOrder_lt.mp (cs.relativeBruhatLT_iff_bruhatLT.mp hz₂))⟩
  rw [hcov, ← cs.bruhatCovBy_iff_covBy, cs.bruhatCovBy_iff, cs.relativeBruhatLE_iff_bruhatLE,
    cs.relativeLength_sub_relativeLength]
  exact and_congr_right fun _ ↦ by omega

/-- **Graded chain interpolation for `(W, ≤_v)`**: whenever `w₁ ≤_v w₂` with
`cs.relativeLength v w₂ - cs.relativeLength v w₁ > 1`, there exists `z : W` satisfying
`w₁ <_v z`, `z ⋖_v w₂` (so `z <_v w₂`), and `cs.relativeLength v w₂ - cs.relativeLength v z = 1`. -/
theorem exists_relativeBruhatLT_between_of_one_lt_sub {v w₁ w₂ : W}
    (hle : cs.RelativeBruhatLE v w₁ w₂)
    (hdiff : 1 < cs.relativeLength v w₂ - cs.relativeLength v w₁) :
    ∃ z : W, cs.RelativeBruhatLT v w₁ z ∧ cs.RelativeBruhatLT v z w₂ ∧
      @CovBy W (cs.relativeBruhatPartialOrder v).toLT z w₂ ∧
      cs.relativeLength v w₂ - cs.relativeLength v z = 1 := by
  have hB : cs.BruhatLE (v⁻¹ * w₁) (v⁻¹ * w₂) := cs.relativeBruhatLE_iff_bruhatLE.mp hle
  rw [cs.relativeLength_sub_relativeLength] at hdiff
  obtain ⟨z₀, hz₀_le, hz₀_step, hz₀_len⟩ :=
    hB.exists_bruhatStep_of_ne (fun heq ↦ by rw [heq] at hdiff; omega)
  refine ⟨v * z₀, ?_, ?_, ?_, ?_⟩
  · rw [cs.relativeBruhatLT_iff_bruhatLT, inv_mul_cancel_left]
    exact cs.bruhatLT_iff.mpr ⟨hz₀_le, fun heq ↦ by rw [heq] at hdiff; omega⟩
  · rw [cs.relativeBruhatLT_iff_bruhatLT, inv_mul_cancel_left]
    exact cs.bruhatLT_iff.mpr ⟨hz₀_step.bruhatLE,
      fun heq ↦ ne_of_lt hz₀_step.length_lt (congrArg cs.length heq)⟩
  · rw [cs.relativeBruhat_covBy_iff, cs.relativeBruhatLE_iff_bruhatLE,
      cs.relativeLength_sub_relativeLength, inv_mul_cancel_left]
    exact ⟨hz₀_step.bruhatLE, by omega⟩
  · rw [cs.relativeLength_sub_relativeLength, inv_mul_cancel_left]; omega

end RelativeBruhatOrder

/-! ### Concrete `[Nontrivial]` separation witnesses in type $A_2$ and $I_2(\infty)$ -/

section NonVacuity

private lemma length_simple_mul_simple_eq_two {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hM : 2 ≤ M i j ∨ M i j = 0) :
    cs.length (cs.simple i * cs.simple j) = 2 := by
  have hred : cs.IsReduced [i, j] := by
    simpa [alternatingWord] using cs.isReduced_alternatingWord (i := i) (i' := j) (m := 2) hM
  have hw : cs.wordProd [i, j] = cs.simple i * cs.simple j := by simp [wordProd_cons]
  rw [← hw, hred.eq]; rfl

private lemma length_simple_triple_eq_three {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hM : 3 ≤ M j i ∨ M j i = 0) :
    cs.length (cs.simple i * (cs.simple j * cs.simple i)) = 3 := by
  have hred : cs.IsReduced [i, j, i] := by
    simpa [alternatingWord] using cs.isReduced_alternatingWord (i := j) (i' := i) (m := 3) hM
  have hw : cs.wordProd [i, j, i] = cs.simple i * (cs.simple j * cs.simple i) := by
    simp [wordProd_cons]
  rw [← hw, hred.eq]; rfl

/-- Concrete `[Nontrivial]` positive and negative benchmark witnesses on `Equiv.Perm (Fin 3)`
equipped with `TauCeti.permCoxeterSystem 3` (type `A₂`). -/
theorem exists_relativeBruhat_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3; let s₀ := cs.simple 0; let s₁ := cs.simple 1
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    (cs.natDist s₁ s₀ = 2 ∧ cs.natDist s₁ (s₀ * s₁) + cs.natDist (s₀ * s₁) s₀ = 4 ∧
      ∃ r : Equiv.Perm (Fin 3), cs.IsReflection r ∧
        cs.BruhatLT (s₁⁻¹ * s₀) (s₁⁻¹ * (r * s₀)) ∧
        cs.BruhatLT ((s₀ * s₁)⁻¹ * (r * s₀)) ((s₀ * s₁)⁻¹ * s₀)) ∧
    (cs.relativeLength s₀ s₀ = -1 ∧ cs.relativeLength s₀ 1 = 0 ∧
      cs.relativeLength s₀ (s₀ * s₁) = 0 ∧ cs.relativeLength s₀ s₁ = 1) ∧
    (@CovBy (Equiv.Perm (Fin 3)) (cs.relativeBruhatPartialOrder s₀).toLT s₀ 1 ∧
      @CovBy (Equiv.Perm (Fin 3)) (cs.relativeBruhatPartialOrder s₀).toLT s₀ (s₀ * s₁) ∧
      ¬ cs.BruhatLE s₀ 1 ∧ ¬ cs.RelativeBruhatLE s₀ 1 s₀ ∧
      ¬ cs.RelativeBruhatLE s₀ 1 (s₀ * s₁) ∧ ¬ cs.RelativeBruhatLE s₀ (s₀ * s₁) 1 ∧
      cs.BruhatLT 1 (s₀ * s₁)) := by
  let cs := TauCeti.permCoxeterSystem 3
  have hlen01 : cs.length (cs.simple 0 * cs.simple 1) = 2 :=
    length_simple_mul_simple_eq_two cs (.inl (by rw [TauCeti.coxeterMatrixA_apply]; decide))
  have hlen10 : cs.length (cs.simple 1 * cs.simple 0) = 2 :=
    length_simple_mul_simple_eq_two cs (.inl (by rw [TauCeti.coxeterMatrixA_apply]; decide))
  have hlen101 : cs.length (cs.simple 1 * (cs.simple 0 * cs.simple 1)) = 3 :=
    length_simple_triple_eq_three cs (.inl (by rw [TauCeti.coxeterMatrixA_apply]; decide))
  have hd1 : cs.natDist (cs.simple 1) (cs.simple 0) = 2 := by
    rw [cs.natDist_apply, cs.inv_simple, hlen10]
  have hd2 : cs.natDist (cs.simple 1) (cs.simple 0 * cs.simple 1) +
      cs.natDist (cs.simple 0 * cs.simple 1) (cs.simple 0) = 4 := by
    have h2 : (cs.simple 0 * cs.simple 1)⁻¹ * cs.simple 0 = cs.simple 1 := by
      rw [mul_inv_rev, cs.inv_simple, cs.inv_simple, mul_assoc, cs.simple_mul_simple_self, mul_one]
    rw [cs.natDist_apply, cs.natDist_apply, cs.inv_simple, hlen101, h2, cs.length_simple]
  obtain ⟨r, hr, hb₁, -, hb₂, -⟩ := cs.exists_isReflection_bruhatLT_of_lt_add
    (v₁ := cs.simple 1) (v₂ := cs.simple 0 * cs.simple 1) (w := cs.simple 0)
    (by rw [hd1, hd2]; omega)
  have hrl_s0 : cs.relativeLength (cs.simple 0) (cs.simple 0) = -1 := by
    rw [cs.relativeLength_self, cs.length_simple]; rfl
  have hrl_s01 : cs.relativeLength (cs.simple 0) (cs.simple 0 * cs.simple 1) = 0 := by
    rw [cs.relativeLength_eq, inv_mul_cancel_left, cs.length_simple, cs.length_simple]; norm_num
  have hrl_s1 : cs.relativeLength (cs.simple 0) (cs.simple 1) = 1 := by
    rw [cs.relativeLength_eq, cs.inv_simple, hlen01, cs.length_simple]; norm_num
  have hne_1_01 : (1 : Equiv.Perm (Fin 3)) ≠ cs.simple 0 * cs.simple 1 := fun heq ↦ by
    have := congrArg cs.length heq; rw [cs.length_one, hlen01] at this; omega
  refine ⟨inferInstance, ⟨hd1, hd2, r, hr, hb₁, hb₂⟩,
    ⟨hrl_s0, cs.relativeLength_one_right (cs.simple 0), hrl_s01, hrl_s1⟩, ⟨?_, ?_,
      fun h ↦ cs.simple_ne_one 0 (cs.bruhatLE_one_iff.mp h),
      fun h ↦ cs.simple_ne_one 0 (cs.relativeBruhatLE_self_iff.mp h).symm,
      fun h ↦ by
        have hlt := h.relativeLength_lt_of_ne hne_1_01
        rw [cs.relativeLength_one_right, hrl_s01] at hlt; omega,
      fun h ↦ by
        have hlt := h.relativeLength_lt_of_ne hne_1_01.symm
        rw [cs.relativeLength_one_right, hrl_s01] at hlt; omega,
      cs.bruhatLT_iff.mpr ⟨cs.one_bruhatLE _, hne_1_01⟩⟩⟩
  · rw [cs.relativeBruhat_covBy_iff, hrl_s0, cs.relativeLength_one_right]
    exact ⟨cs.self_relativeBruhatLE (cs.simple 0) 1, by omega⟩
  · rw [cs.relativeBruhat_covBy_iff, hrl_s0, hrl_s01]
    exact ⟨cs.self_relativeBruhatLE (cs.simple 0) (cs.simple 0 * cs.simple 1), by omega⟩

/-- Concrete `[Nontrivial]` and infinite-group benchmark witness on
`CoxeterMatrix.infiniteDihedral.toCoxeterSystem` (type `I₂(∞)`). -/
theorem exists_relativeBruhat_witness_infiniteDihedral :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let s₀ := cs.simple 0; let s₁ := cs.simple 1; let v := s₀ * s₁
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
    ¬ Finite CoxeterMatrix.infiniteDihedral.Group ∧
    cs.relativeLength v v = -2 ∧ cs.relativeLength v s₀ = -1 ∧
    cs.relativeLength v 1 = 0 ∧ cs.relativeLength v s₁ = 1 ∧
    @CovBy CoxeterMatrix.infiniteDihedral.Group (cs.relativeBruhatPartialOrder v).toLT v s₀ ∧
    @CovBy CoxeterMatrix.infiniteDihedral.Group (cs.relativeBruhatPartialOrder v).toLT s₀ 1 ∧
    @CovBy CoxeterMatrix.infiniteDihedral.Group (cs.relativeBruhatPartialOrder v).toLT 1 s₁ ∧
    ¬ @CovBy CoxeterMatrix.infiniteDihedral.Group (cs.relativeBruhatPartialOrder v).toLT v s₁ := by
  let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hv_len : cs.length (cs.simple 0 * cs.simple 1) = 2 := length_simple_mul_simple_eq_two cs
    (.inr (by rw [CoxeterMatrix.infiniteDihedral_apply]; decide))
  have h10_len : cs.length (cs.simple 1 * cs.simple 0) = 2 := length_simple_mul_simple_eq_two cs
    (.inr (by rw [CoxeterMatrix.infiniteDihedral_apply]; decide))
  have h101_len : cs.length (cs.simple 1 * cs.simple 0 * cs.simple 1) = 3 := by
    rw [mul_assoc]; exact length_simple_triple_eq_three cs
      (.inr (by rw [CoxeterMatrix.infiniteDihedral_apply]; decide))
  have hvinv : (cs.simple 0 * cs.simple 1)⁻¹ = cs.simple 1 * cs.simple 0 := by
    rw [mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have hvinv_s0 : (cs.simple 0 * cs.simple 1)⁻¹ * cs.simple 0 = cs.simple 1 := by
    rw [hvinv, mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hrl_v : cs.relativeLength (cs.simple 0 * cs.simple 1) (cs.simple 0 * cs.simple 1) = -2 := by
    rw [cs.relativeLength_self, hv_len]; rfl
  have hrl_s0 : cs.relativeLength (cs.simple 0 * cs.simple 1) (cs.simple 0) = -1 := by
    rw [cs.relativeLength_eq, hvinv_s0, cs.length_simple, hv_len]; norm_num
  have hrl_1 : cs.relativeLength (cs.simple 0 * cs.simple 1) 1 = 0 := cs.relativeLength_one_right _
  have hrl_s1 : cs.relativeLength (cs.simple 0 * cs.simple 1) (cs.simple 1) = 1 := by
    rw [cs.relativeLength_eq, hvinv, h101_len, hv_len]; norm_num
  refine ⟨inferInstance, CoxeterMatrix.not_finite_infiniteDihedral_group,
    hrl_v, hrl_s0, hrl_1, hrl_s1, ?_, ?_, ?_, ?_⟩
  · rw [cs.relativeBruhat_covBy_iff, hrl_v, hrl_s0]; exact ⟨cs.self_relativeBruhatLE _ _, by omega⟩
  · rw [cs.relativeBruhat_covBy_iff, cs.relativeBruhatLE_iff_bruhatLE, hvinv_s0, mul_one, hvinv,
      hrl_s0, hrl_1]
    exact ⟨(cs.bruhatStep_mul_simple 0 (by rw [cs.length_simple, h10_len]; omega)).bruhatLE,
      by omega⟩
  · rw [cs.relativeBruhat_covBy_iff, cs.relativeBruhatLE_iff_bruhatLE, mul_one, hvinv,
      hrl_1, hrl_s1]
    exact ⟨(cs.bruhatStep_mul_simple 1 (by rw [h10_len, h101_len]; omega)).bruhatLE, by omega⟩
  · rw [cs.relativeBruhat_covBy_iff, hrl_v, hrl_s1]; omega

end NonVacuity
end CoxeterSystem
