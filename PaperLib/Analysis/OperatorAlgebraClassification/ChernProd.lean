module

public import PaperLib.Analysis.OperatorAlgebraClassification.DiffForms

/-!
# Block-Diagonal Additivity and External Tensor Multiplicativity of the Chern Character

Proves block-diagonal additivity (`SmoothTraceAlg.chernDeg_blockDiag`,
`SmoothTraceAlg.chernChar_blockDiag`) and external tensor product multiplicativity
(`SmoothTraceAlg.chernChar_externalProd`) for `SmoothTraceAlg.chernChar`, together with the
left and right exterior-form embeddings `extEmbedLeft` and `extEmbedRight`.

## Main declarations

* `CStarAlgebra.SmoothTraceAlg.chernDeg_blockDiag`,
  `CStarAlgebra.SmoothTraceAlg.chernChar_blockDiag`: block-diagonal additivity of the degree-`r`
  and total Chern characters in matrix algebras.
* `CStarAlgebra.extEmbedLeft`, `CStarAlgebra.extEmbedRight`, `CStarAlgebra.castAddEmb`,
  `CStarAlgebra.natAddEmb`: coordinate embeddings of exterior forms on `Fin n₁` and `Fin n₂`
  into `ExtForm (n₁ + n₂)`, with algebraic API (`extEmbedLeft_apply`, `extEmbedRight_apply`,
  `extEmbedLeft_zero`, `extEmbedRight_zero`, `extEmbedLeft_smul`, `extEmbedRight_smul`,
  `extEmbedLeft_sum`, `extEmbedRight_sum`, `extEmbedLeft_single`, `extEmbedRight_single`).
* `CStarAlgebra.SmoothTraceAlg.formOf0_idemp_comm_diff_sq`: fundamental differential identities
  for an idempotent 0-form and its exterior derivative.
* `CStarAlgebra.SmoothTraceAlg.chernChar_externalProd`: external tensor product multiplicativity
  of `SmoothTraceAlg.chernChar`.
-/

@[expose] public section

namespace CStarAlgebra

section SmoothTraceAlgebra

/-- Block-diagonal additivity of `chernDeg` in matrix algebras `Matrix (Fin (m₁ + m₂)) ...`. -/
theorem SmoothTraceAlg.chernDeg_blockDiag {n m₁ m₂ : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : Matrix (Fin m₁) (Fin m₁) E) (q : Matrix (Fin m₂) (Fin m₂) E)
    (r : ℕ) :
    let e := finSumFinEquiv (m := m₁) (n := m₂)
    (S.matrix (m₁ + m₂)).chernDeg r (Matrix.reindex e e (Matrix.fromBlocks p 0 0 q)) =
      (S.matrix m₁).chernDeg r p + (S.matrix m₂).chernDeg r q := by
  intro e
  let Ssum : SmoothTraceAlg n (Matrix (Fin m₁) (Fin m₁) E × Matrix (Fin m₂) (Fin m₂) E) :=
    { deriv := fun a ↦
        { toFun := fun x ↦ ((S.matrix m₁).deriv a x.1, (S.matrix m₂).deriv a x.2)
          map_add' := fun x y ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
          map_smul' := fun c x ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
      deriv_mul := fun a x y ↦
        Prod.ext ((S.matrix m₁).deriv_mul a x.1 y.1) ((S.matrix m₂).deriv_mul a x.2 y.2)
      deriv_comm := fun a b x ↦
        Prod.ext ((S.matrix m₁).deriv_comm a b x.1) ((S.matrix m₂).deriv_comm a b x.2)
      tr :=
        { toFun := fun x ↦ (S.matrix m₁).tr x.1 + (S.matrix m₂).tr x.2
          map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
          map_smul' := fun c x ↦ by simp [mul_add] }
      tr_mul_comm := fun x y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
          (S.matrix m₁).tr_mul_comm, (S.matrix m₂).tr_mul_comm]
      tr_deriv := fun a x ↦ by
        simp [SmoothTraceAlg.tr_deriv] }
  let φ : (Matrix (Fin m₁) (Fin m₁) E × Matrix (Fin m₂) (Fin m₂) E) →ₐ[ℂ]
      Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) E :=
    { toFun := fun x ↦ Matrix.reindex e e (Matrix.fromBlocks x.1 0 0 x.2)
      map_one' := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
          Prod.fst_one, Prod.snd_one]
        cases h1 : e.symm i <;> cases h2 : e.symm j
        · simp [Matrix.fromBlocks, Matrix.one_apply, ← e.symm.injective.eq_iff, h1, h2]
        · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
          simp [Matrix.fromBlocks, hne]
        · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
          simp [Matrix.fromBlocks, hne]
        · simp [Matrix.fromBlocks, Matrix.one_apply, ← e.symm.injective.eq_iff, h1, h2]
      map_mul' := fun x y ↦ by
        rw [show (Matrix.reindex e e : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) E → _) =
            Matrix.reindexAlgEquiv ℂ E e from rfl, ← map_mul, Matrix.fromBlocks_multiply]
        simp
      map_zero' := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.zero_apply,
          Prod.fst_zero, Prod.snd_zero]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.fromBlocks]
      map_add' := fun x y ↦ by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
          Prod.fst_add, Prod.snd_add]
        cases e.symm i <;> cases e.symm j <;> simp [Matrix.fromBlocks]
      commutes' := fun c ↦ by
        ext i j
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, Matrix.one_apply]
        cases h1 : e.symm i <;> cases h2 : e.symm j
        · simp [Matrix.fromBlocks, Matrix.one_apply, ← e.symm.injective.eq_iff, h1, h2]
        · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
          simp [Matrix.fromBlocks, hne]
        · have hne : i ≠ j := fun hij ↦ by subst hij; rw [h1] at h2; cases h2
          simp [Matrix.fromBlocks, hne]
        · simp [Matrix.fromBlocks, Matrix.one_apply, ← e.symm.injective.eq_iff, h1, h2] }
  have hderiv : ∀ a x, (S.matrix (m₁ + m₂)).deriv a (φ x) = φ (Ssum.deriv a x) := fun a x ↦ by
    ext i j
    change S.deriv a (Matrix.fromBlocks x.1 0 0 x.2 (e.symm i) (e.symm j)) =
      Matrix.fromBlocks ((S.matrix m₁).deriv a x.1) 0 0 ((S.matrix m₂).deriv a x.2)
        (e.symm i) (e.symm j)
    cases e.symm i <;> cases e.symm j <;> simp [Matrix.fromBlocks]
  have htr : ∀ x, (S.matrix (m₁ + m₂)).tr (φ x) = Ssum.tr x := fun x ↦ by
    change ∑ i : Fin (m₁ + m₂), S.tr (Matrix.fromBlocks x.1 0 0 x.2 (e.symm i) (e.symm i)) =
      (∑ i : Fin m₁, S.tr (x.1 i i)) + ∑ j : Fin m₂, S.tr (x.2 j j)
    rw [Fintype.sum_equiv e.symm _ (fun k ↦ S.tr (Matrix.fromBlocks x.1 0 0 x.2 k k))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp [Matrix.fromBlocks]
  have hmap : (S.matrix (m₁ + m₂)).chernDeg r (φ (p, q)) = Ssum.chernDeg r (p, q) :=
    Ssum.chernDeg_map (S.matrix (m₁ + m₂)) φ hderiv htr r (p, q)
  change (S.matrix (m₁ + m₂)).chernDeg r (φ (p, q)) = _
  rw [hmap]
  have hprod_mul : ∀ (α β : DiffForm n (Matrix (Fin m₁) (Fin m₁) E × Matrix (Fin m₂) (Fin m₂) E)),
      formMul α β = fun u ↦
        (formMul (fun v ↦ (α v).1) (fun v ↦ (β v).1) u,
         formMul (fun v ↦ (α v).2) (fun v ↦ (β v).2) u) := fun α β ↦ by
    funext u
    refine Prod.ext ?_ ?_
    · dsimp only; rw [formMul_apply, formMul_apply]; simp [Prod.fst_sum]
    · dsimp only; rw [formMul_apply, formMul_apply]; simp [Prod.snd_sum]
  have hprod_diff : ∀ α : DiffForm n (Matrix (Fin m₁) (Fin m₁) E × Matrix (Fin m₂) (Fin m₂) E),
      Ssum.formDiff α = fun u ↦
        ((S.matrix m₁).formDiff (fun v ↦ (α v).1) u,
         (S.matrix m₂).formDiff (fun v ↦ (α v).2) u) := fun α ↦ by
    funext u
    refine Prod.ext ?_ ?_
    · dsimp only; rw [SmoothTraceAlg.formDiff_apply, SmoothTraceAlg.formDiff_apply]
      simp [Ssum, Prod.fst_sum]
    · dsimp only; rw [SmoothTraceAlg.formDiff_apply, SmoothTraceAlg.formDiff_apply]
      simp [Ssum, Prod.snd_sum]
  have hprod_pow : ∀ (α : DiffForm n (Matrix (Fin m₁) (Fin m₁) E × Matrix (Fin m₂) (Fin m₂) E))
      (k : ℕ), formPow α k = fun u ↦
        (formPow (fun v ↦ (α v).1) k u, formPow (fun v ↦ (α v).2) k u) := fun α k ↦ by
    induction k with
    | zero =>
      ext u
      · simp [formPow_zero, formOne_def, formOf0_apply, Pi.single_apply]; split_ifs <;> rfl
      · simp [formPow_zero, formOne_def, formOf0_apply, Pi.single_apply]; split_ifs <;> rfl
    | succ k ih =>
      rw [formPow_succ, ih, hprod_mul]
      ext u <;> rfl
  have hof0 : formOf0 (n := n) (p, q) = fun u ↦ (formOf0 p u, formOf0 q u) := by
    ext u
    · simp [formOf0_apply, Pi.single_apply]; split_ifs <;> rfl
    · simp [formOf0_apply, Pi.single_apply]; split_ifs <;> rfl
  ext u
  simp only [SmoothTraceAlg.chernDeg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    SmoothTraceAlg.formTr_apply]
  rw [hof0, hprod_diff, hprod_pow, hprod_mul]
  simp only [Ssum, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Block-diagonal additivity of `chernChar` in matrix algebras. -/
theorem SmoothTraceAlg.chernChar_blockDiag {n m₁ m₂ : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) (p : Matrix (Fin m₁) (Fin m₁) E) (q : Matrix (Fin m₂) (Fin m₂) E) :
    let e := finSumFinEquiv (m := m₁) (n := m₂)
    (S.matrix (m₁ + m₂)).chernChar (Matrix.reindex e e (Matrix.fromBlocks p 0 0 q)) =
      (S.matrix m₁).chernChar p + (S.matrix m₂).chernChar q := by
  intro e
  simp only [SmoothTraceAlg.chernChar_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ S.chernDeg_blockDiag p q r

/-- Embed an exterior form on `Fin n₁` into `Fin (n₁ + n₂)` via `Fin.castAdd n₂`. -/
noncomputable def extEmbedLeft {n₁ n₂ : ℕ} (ω : ExtForm n₁) : ExtForm (n₁ + n₂) :=
  fun u ↦
    if ∀ x ∈ u, (x : ℕ) < n₁ then
      ω (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn)
    else 0

/-- Embed an exterior form on `Fin n₂` into `Fin (n₁ + n₂)` via `Fin.natAdd n₁`. -/
noncomputable def extEmbedRight {n₁ n₂ : ℕ} (ω : ExtForm n₂) : ExtForm (n₁ + n₂) :=
  fun u ↦
    if ∀ x ∈ u, n₁ ≤ (x : ℕ) then
      ω (u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn)
    else 0

/-- Coordinate evaluation formula for `extEmbedLeft` on a subset `u : Finset (Fin (n₁ + n₂))`. -/
lemma extEmbedLeft_apply {n₁ n₂ : ℕ} (ω : ExtForm n₁) (u : Finset (Fin (n₁ + n₂))) :
    extEmbedLeft (n₂ := n₂) ω u =
      if ∀ x ∈ u, (x : ℕ) < n₁ then
        ω (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn)
      else 0 := rfl

/-- Coordinate evaluation formula for `extEmbedRight` on a subset `u : Finset (Fin (n₁ + n₂))`. -/
lemma extEmbedRight_apply {n₁ n₂ : ℕ} (ω : ExtForm n₂) (u : Finset (Fin (n₁ + n₂))) :
    extEmbedRight (n₁ := n₁) ω u =
      if ∀ x ∈ u, n₁ ≤ (x : ℕ) then
        ω (u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn)
      else 0 := rfl

/-- Left exterior-form embedding preserves zero. -/
@[simp] lemma extEmbedLeft_zero {n₁ n₂ : ℕ} :
    extEmbedLeft (n₂ := n₂) (0 : ExtForm n₁) = 0 := by
  ext u; simp [extEmbedLeft]

/-- Right exterior-form embedding preserves zero. -/
@[simp] lemma extEmbedRight_zero {n₁ n₂ : ℕ} :
    extEmbedRight (n₁ := n₁) (0 : ExtForm n₂) = 0 := by
  ext u; simp [extEmbedRight]

/-- Left exterior-form embedding commutes with complex scalar multiplication. -/
lemma extEmbedLeft_smul {n₁ n₂ : ℕ} (c : ℂ) (ω : ExtForm n₁) :
    extEmbedLeft (n₂ := n₂) (c • ω) = c • extEmbedLeft (n₂ := n₂) ω := by
  ext u; simp only [extEmbedLeft, Pi.smul_apply]; split_ifs <;> simp

/-- Right exterior-form embedding commutes with complex scalar multiplication. -/
lemma extEmbedRight_smul {n₁ n₂ : ℕ} (c : ℂ) (ω : ExtForm n₂) :
    extEmbedRight (n₁ := n₁) (c • ω) = c • extEmbedRight (n₁ := n₁) ω := by
  ext u; simp only [extEmbedRight, Pi.smul_apply]; split_ifs <;> simp

/-- Left exterior-form embedding commutes with finite sums. -/
lemma extEmbedLeft_sum {n₁ n₂ : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ExtForm n₁) :
    extEmbedLeft (n₂ := n₂) (∑ i ∈ s, f i) = ∑ i ∈ s, extEmbedLeft (n₂ := n₂) (f i) := by
  ext u; simp only [extEmbedLeft, Finset.sum_apply]; split_ifs <;> simp

/-- Right exterior-form embedding commutes with finite sums. -/
lemma extEmbedRight_sum {n₁ n₂ : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ExtForm n₂) :
    extEmbedRight (n₁ := n₁) (∑ i ∈ s, f i) = ∑ i ∈ s, extEmbedRight (n₁ := n₁) (f i) := by
  ext u; simp only [extEmbedRight, Finset.sum_apply]; split_ifs <;> simp

/-- Order-preserving embedding `Fin n₁ ↪ Fin (n₁ + n₂)` via `Fin.castAdd`. -/
def castAddEmb (n₁ n₂ : ℕ) : Fin n₁ ↪ Fin (n₁ + n₂) :=
  ⟨Fin.castAdd n₂, Fin.castAdd_injective n₁ n₂⟩

/-- Order-preserving embedding `Fin n₂ ↪ Fin (n₁ + n₂)` via `Fin.natAdd`. -/
def natAddEmb (n₁ n₂ : ℕ) : Fin n₂ ↪ Fin (n₁ + n₂) :=
  ⟨Fin.natAdd n₁, Fin.natAdd_injective n₂ n₁⟩

private lemma preimage_castAdd_map {n₁ n₂ : ℕ} (s : Finset (Fin n₁)) :
    (s.map (castAddEmb n₁ n₂)).preimage (Fin.castAdd n₂)
      (Fin.castAdd_injective n₁ n₂).injOn = s := by
  ext a; simp [castAddEmb]

private lemma preimage_natAdd_map {n₁ n₂ : ℕ} (t : Finset (Fin n₂)) :
    (t.map (natAddEmb n₁ n₂)).preimage (Fin.natAdd n₁)
      (Fin.natAdd_injective n₂ n₁).injOn = t := by
  ext b; simp [natAddEmb]

private lemma map_preimage_castAdd {n₁ n₂ : ℕ} {u : Finset (Fin (n₁ + n₂))}
    (hu : ∀ x ∈ u, (x : ℕ) < n₁) :
    (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn).map (castAddEmb n₁ n₂) =
      u := by
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage, castAddEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx; exact ⟨⟨x.1, hu x hx⟩, by simpa using hx, Fin.ext rfl⟩

private lemma map_preimage_natAdd {n₁ n₂ : ℕ} {u : Finset (Fin (n₁ + n₂))}
    (hu : ∀ x ∈ u, n₁ ≤ (x : ℕ)) :
    (u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn).map (natAddEmb n₁ n₂) =
      u := by
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage, natAddEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb
  · intro hx
    have hge := hu x hx
    refine ⟨⟨x.1 - n₁, by have := x.2; omega⟩, ?_, Fin.ext (by simp; omega)⟩
    have heq : Fin.natAdd n₁ ⟨x.1 - n₁, by have := x.2; omega⟩ = x := Fin.ext (by simp; omega)
    simpa [heq] using hx

private lemma extSign_map_strictMono {m n : ℕ} (f : Fin m ↪ Fin n)
    (hf : StrictMono f) (s t : Finset (Fin m)) :
    extSign (s.map f) (t.map f) = extSign s t := by
  simp only [extSign_def]
  congr 1
  refine (Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨Finset.mem_map_of_mem f hp.1.1, Finset.mem_map_of_mem f hp.1.2⟩, hf hp.2⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (f.injective (congrArg Prod.fst heq)) (f.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map] at hq
    obtain ⟨⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩, hlt⟩ := hq
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩,
      Prod.ext hfa hfb⟩
    exact hf.lt_iff_lt.mp (hfa ▸ hfb ▸ hlt)

private lemma extSign_castAdd_natAdd {n₁ n₂ : ℕ}
    (s : Finset (Fin n₁)) (t : Finset (Fin n₂)) :
    extSign (s.map (castAddEmb n₁ n₂)) (t.map (natAddEmb n₁ n₂)) = 1 := by
  simp only [extSign_def]
  have hempty : ((s.map (castAddEmb n₁ n₂)) ×ˢ (t.map (natAddEmb n₁ n₂))).filter
      (fun p ↦ p.2 < p.1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_map, castAddEmb, natAddEmb,
      Function.Embedding.coeFn_mk] at hp
    obtain ⟨⟨a, _, ha⟩, ⟨b, _, hb⟩⟩ := hp
    rw [← ha, ← hb, Fin.lt_def]
    simp only [Fin.val_natAdd, Fin.val_castAdd]
    omega
  rw [hempty, Finset.card_empty, pow_zero]

private lemma extSign_natAdd_castAdd {n₁ n₂ : ℕ}
    (t : Finset (Fin n₂)) (s : Finset (Fin n₁)) :
    extSign (t.map (natAddEmb n₁ n₂)) (s.map (castAddEmb n₁ n₂)) =
      (-1 : ℂ) ^ (s.card * t.card) := by
  have hdisj : Disjoint (s.map (castAddEmb n₁ n₂)) (t.map (natAddEmb n₁ n₂)) := by
    refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    simp only [Finset.mem_map, castAddEmb, natAddEmb, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, hb⟩ := h2
    have := congrArg Fin.val hb
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  rw [extSign_comm hdisj, extSign_castAdd_natAdd, mul_one,
    Finset.card_map, Finset.card_map]

/-- Action of `extEmbedLeft` on a basis exterior form `Pi.single s c`. -/
lemma extEmbedLeft_single {n₁ n₂ : ℕ} (s : Finset (Fin n₁)) (c : ℂ) :
    extEmbedLeft (n₂ := n₂) (Pi.single s c) =
      Pi.single (s.map (castAddEmb n₁ n₂)) c := by
  ext u
  simp only [extEmbedLeft, Pi.single_apply]
  by_cases h : ∀ x ∈ u, (x : ℕ) < n₁
  · rw [ite_eq_left h]
    have hiff : u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn = s ↔
        u = s.map (castAddEmb n₁ n₂) := by
      constructor
      · intro heq; rw [← heq, map_preimage_castAdd h]
      · rintro rfl; exact preimage_castAdd_map s
    simp only [hiff]
  · rw [ite_eq_right h]
    have hne : u ≠ s.map (castAddEmb n₁ n₂) := by
      rintro rfl
      apply h
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.2
    simp [hne]

/-- Action of `extEmbedRight` on a basis exterior form `Pi.single t c`. -/
lemma extEmbedRight_single {n₁ n₂ : ℕ} (t : Finset (Fin n₂)) (c : ℂ) :
    extEmbedRight (n₁ := n₁) (Pi.single t c) =
      Pi.single (t.map (natAddEmb n₁ n₂)) c := by
  ext u
  simp only [extEmbedRight, Pi.single_apply]
  by_cases h : ∀ x ∈ u, n₁ ≤ (x : ℕ)
  · rw [ite_eq_left h]
    have hiff : u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn = t ↔
        u = t.map (natAddEmb n₁ n₂) := by
      constructor
      · intro heq; rw [← heq, map_preimage_natAdd h]
      · rintro rfl; exact preimage_natAdd_map t
    simp only [hiff]
  · rw [ite_eq_right h]
    have hne : u ≠ t.map (natAddEmb n₁ n₂) := by
      rintro rfl
      apply h
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx
      simp [natAddEmb]
    simp [hne]

private lemma split_filter_preimage_left {n₁ n₂ : ℕ} (u : Finset (Fin (n₁ + n₂))) :
    (u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁)).preimage (Fin.castAdd n₂)
        (Fin.castAdd_injective n₁ n₂).injOn =
      u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn := by
  ext a; simp [a.2]

private lemma split_filter_preimage_right {n₁ n₂ : ℕ} (u : Finset (Fin (n₁ + n₂))) :
    (u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ))).preimage (Fin.natAdd n₁)
        (Fin.natAdd_injective n₂ n₁).injOn =
      u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn := by
  ext b; simp

private lemma split_sdiff_filter_lt {n₁ n₂ : ℕ} (u : Finset (Fin (n₁ + n₂))) :
    u \ u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁) =
      u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ)) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt]
  exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, hn hx⟩, fun ⟨hx, hge⟩ ↦ ⟨hx, fun _ ↦ hge⟩⟩

private lemma split_sdiff_filter_ge {n₁ n₂ : ℕ} (u : Finset (Fin (n₁ + n₂))) :
    u \ u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ)) =
      u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
  exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, hn hx⟩, fun ⟨hx, hlt⟩ ↦ ⟨hx, fun _ ↦ hlt⟩⟩

private noncomputable def formEmbedLeft {n₁ n₂ : ℕ} {E₁ E : Type*} [Ring E₁] [Algebra ℂ E₁]
    [Ring E] [Algebra ℂ E] (ι₁ : E₁ →ₐ[ℂ] E) (α : DiffForm n₁ E₁) : DiffForm (n₁ + n₂) E :=
  fun u ↦
    if ∀ x ∈ u, (x : ℕ) < n₁ then
      ι₁ (α (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn))
    else 0

private noncomputable def formEmbedRight {n₁ n₂ : ℕ} {E₂ E : Type*} [Ring E₂] [Algebra ℂ E₂]
    [Ring E] [Algebra ℂ E] (ι₂ : E₂ →ₐ[ℂ] E) (β : DiffForm n₂ E₂) : DiffForm (n₁ + n₂) E :=
  fun u ↦
    if ∀ x ∈ u, n₁ ≤ (x : ℕ) then
      ι₂ (β (u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn))
    else 0

private lemma formEmbedLeft_of0 {n₁ n₂ : ℕ} {E₁ E : Type*} [Ring E₁] [Algebra ℂ E₁]
    [Ring E] [Algebra ℂ E] (ι₁ : E₁ →ₐ[ℂ] E) (x : E₁) :
    formEmbedLeft (n₂ := n₂) ι₁ (formOf0 (n := n₁) x) = formOf0 (n := n₁ + n₂) (ι₁ x) := by
  ext u
  simp only [formEmbedLeft, formOf0_apply, Pi.single_apply]
  by_cases hu : u = ∅
  · subst hu; simp
  · simp only [hu, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hu
      rw [← map_preimage_castAdd h1, h2, Finset.map_empty]
    · simp
    · rfl

private lemma formEmbedRight_of0 {n₁ n₂ : ℕ} {E₂ E : Type*} [Ring E₂] [Algebra ℂ E₂]
    [Ring E] [Algebra ℂ E] (ι₂ : E₂ →ₐ[ℂ] E) (y : E₂) :
    formEmbedRight (n₁ := n₁) ι₂ (formOf0 (n := n₂) y) = formOf0 (n := n₁ + n₂) (ι₂ y) := by
  ext u
  simp only [formEmbedRight, formOf0_apply, Pi.single_apply]
  by_cases hu : u = ∅
  · subst hu; simp
  · simp only [hu, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hu
      rw [← map_preimage_natAdd h1, h2, Finset.map_empty]
    · simp
    · rfl

private lemma formEmbedLeft_diff_of0 {n₁ n₂ : ℕ} {E₁ E : Type*} [Ring E₁] [Algebra ℂ E₁]
    [Ring E] [Algebra ℂ E] (S₁ : SmoothTraceAlg n₁ E₁) (S : SmoothTraceAlg (n₁ + n₂) E)
    (ι₁ : E₁ →ₐ[ℂ] E)
    (hd₁_left : ∀ (a : Fin n₁) (x : E₁), S.deriv (Fin.castAdd n₂ a) (ι₁ x) = ι₁ (S₁.deriv a x))
    (hd₁_right : ∀ (b : Fin n₂) (x : E₁), S.deriv (Fin.natAdd n₁ b) (ι₁ x) = 0) (x : E₁) :
    S.formDiff (formOf0 (n := n₁ + n₂) (ι₁ x)) =
      formEmbedLeft (n₂ := n₂) ι₁ (S₁.formDiff (formOf0 (n := n₁) x)) := by
  ext u
  rw [S.formDiff_of0]
  by_cases hcard : u.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.sum_singleton, Finset.erase_singleton, ↓reduceIte, formEmbedLeft,
      Finset.mem_singleton, forall_eq]
    split_ifs with ha
    · have ha_eq : a = Fin.castAdd n₂ ⟨a.1, ha⟩ := Fin.ext rfl
      have hval : S.deriv a (ι₁ x) = ι₁ (S₁.deriv ⟨a.1, ha⟩ x) := by
        rw [← hd₁_left]; exact congrArg (fun b ↦ S.deriv b (ι₁ x)) ha_eq
      have hpre : ({a} : Finset (Fin (n₁ + n₂))).preimage (Fin.castAdd n₂)
          (Fin.castAdd_injective n₁ n₂).injOn = {⟨a.1, ha⟩} := by
        ext b; simp [Fin.ext_iff]
      rw [hpre, S₁.formDiff_of0_singleton, hval]
    · push Not at ha
      have ha_eq : a = Fin.natAdd n₁ ⟨a.1 - n₁, by have := a.2; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [ha_eq, hd₁_right]
  · have h1 : ∑ a ∈ u, (if u.erase a = ∅ then S.deriv a (ι₁ x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : u.erase a ≠ ∅ := fun heq ↦ by
        have := Finset.card_erase_add_one ha
        rw [heq, Finset.card_empty] at this; omega
      simp [hne]
    rw [h1]
    simp only [formEmbedLeft]
    split_ifs with hlt
    · have hne : (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn).card ≠ 1 := by
        have hc := congrArg Finset.card (map_preimage_castAdd hlt)
        rw [Finset.card_map] at hc; omega
      rw [S₁.isHomogForm_diff (isHomogForm_of0 x) _ hne, map_zero]
    · rfl

private lemma formEmbedRight_diff_of0 {n₁ n₂ : ℕ} {E₂ E : Type*} [Ring E₂] [Algebra ℂ E₂]
    [Ring E] [Algebra ℂ E] (S₂ : SmoothTraceAlg n₂ E₂) (S : SmoothTraceAlg (n₁ + n₂) E)
    (ι₂ : E₂ →ₐ[ℂ] E)
    (hd₂_left : ∀ (a : Fin n₁) (y : E₂), S.deriv (Fin.castAdd n₂ a) (ι₂ y) = 0)
    (hd₂_right : ∀ (b : Fin n₂) (y : E₂), S.deriv (Fin.natAdd n₁ b) (ι₂ y) = ι₂ (S₂.deriv b y))
    (y : E₂) :
    S.formDiff (formOf0 (n := n₁ + n₂) (ι₂ y)) =
      formEmbedRight (n₁ := n₁) ι₂ (S₂.formDiff (formOf0 (n := n₂) y)) := by
  ext u
  rw [S.formDiff_of0]
  by_cases hcard : u.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [Finset.sum_singleton, Finset.erase_singleton, ↓reduceIte, formEmbedRight,
      Finset.mem_singleton, forall_eq]
    split_ifs with ha
    · have ha_eq : a = Fin.natAdd n₁ ⟨a.1 - n₁, by have := a.2; omega⟩ :=
        Fin.ext (by simp; omega)
      have hval : S.deriv a (ι₂ y) = ι₂ (S₂.deriv ⟨a.1 - n₁, by have := a.2; omega⟩ y) := by
        rw [← hd₂_right]; exact congrArg (fun b ↦ S.deriv b (ι₂ y)) ha_eq
      have hpre : ({a} : Finset (Fin (n₁ + n₂))).preimage (Fin.natAdd n₁)
          (Fin.natAdd_injective n₂ n₁).injOn = {⟨a.1 - n₁, by have := a.2; omega⟩} := by
        ext b
        simp only [Finset.mem_preimage, Finset.mem_singleton, Fin.ext_iff, Fin.val_natAdd]
        omega
      rw [hpre, S₂.formDiff_of0_singleton, hval]
    · push Not at ha
      have ha_eq : a = Fin.castAdd n₂ ⟨a.1, ha⟩ := Fin.ext rfl
      rw [ha_eq, hd₂_left]
  · have h1 : ∑ a ∈ u, (if u.erase a = ∅ then S.deriv a (ι₂ y) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hne : u.erase a ≠ ∅ := fun heq ↦ by
        have := Finset.card_erase_add_one ha
        rw [heq, Finset.card_empty] at this; omega
      simp [hne]
    rw [h1]
    simp only [formEmbedRight]
    split_ifs with hge
    · have hne : (u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn).card ≠ 1 := by
        have hc := congrArg Finset.card (map_preimage_natAdd hge)
        rw [Finset.card_map] at hc; omega
      rw [S₂.isHomogForm_diff (isHomogForm_of0 y) _ hne, map_zero]
    · rfl

private lemma formEmbedLeft_mul {n₁ n₂ : ℕ} {E₁ E : Type*} [Ring E₁] [Algebra ℂ E₁]
    [Ring E] [Algebra ℂ E] (ι₁ : E₁ →ₐ[ℂ] E) (α β : DiffForm n₁ E₁) :
    formMul (formEmbedLeft (n₂ := n₂) ι₁ α) (formEmbedLeft (n₂ := n₂) ι₁ β) =
      formEmbedLeft (n₂ := n₂) ι₁ (formMul α β) := by
  ext u
  simp only [formMul_apply, formEmbedLeft]
  by_cases hu : ∀ x ∈ u, (x : ℕ) < n₁
  · rw [ite_eq_left hu, map_sum]
    let u₁ := u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn
    refine Finset.sum_bij
      (fun s _ ↦ s.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn)
      (fun s hs ↦ Finset.mem_powerset.mpr fun a ha ↦
        Finset.mem_preimage.mpr (Finset.mem_powerset.mp hs (Finset.mem_preimage.mp ha)))
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 : ∀ x ∈ s₁, (x : ℕ) < n₁ := fun x hx ↦ hu x (Finset.mem_powerset.mp hs₁ hx)
        have h2 : ∀ x ∈ s₂, (x : ℕ) < n₁ := fun x hx ↦ hu x (Finset.mem_powerset.mp hs₂ hx)
        rw [← map_preimage_castAdd h1, ← map_preimage_castAdd h2, heq])
      (fun s₁ hs₁ ↦ ⟨s₁.map (castAddEmb n₁ n₂),
        Finset.mem_powerset.mpr fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_preimage.mp (Finset.mem_powerset.mp hs₁ ha),
        preimage_castAdd_map s₁⟩)
      (fun s hs ↦ ?_)
    have hs1 : ∀ x ∈ s, (x : ℕ) < n₁ := fun x hx ↦ hu x (Finset.mem_powerset.mp hs hx)
    have hsd1 : ∀ x ∈ u \ s, (x : ℕ) < n₁ := fun x hx ↦ hu x (Finset.mem_sdiff.mp hx).1
    have hpre_sd : (u \ s).preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn =
        u₁ \ s.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn := by
      ext a; simp [u₁]
    rw [ite_eq_left hs1, ite_eq_left hsd1, map_smul, map_mul]
    have hsign : extSign s (u \ s) = extSign
        (s.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn)
        ((u \ s).preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn) := by
      conv_lhs =>
        arg 1; rw [← map_preimage_castAdd hs1]
      conv_lhs =>
        arg 2; rw [← map_preimage_castAdd hsd1]
      exact extSign_map_strictMono (castAddEmb n₁ n₂) (fun a b h ↦ h) _ _
    rw [hsign, hpre_sd]
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs1 : ∀ x ∈ s, (x : ℕ) < n₁
    · have hsd : ¬∀ x ∈ u \ s, (x : ℕ) < n₁ := fun hsd1 ↦ hu fun x hx ↦
        if hxs : x ∈ s then hs1 x hxs else hsd1 x (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
      rw [ite_eq_right hsd, mul_zero, smul_zero]
    · rw [ite_eq_right hs1, zero_mul, smul_zero]

private lemma formEmbedRight_mul {n₁ n₂ : ℕ} {E₂ E : Type*} [Ring E₂] [Algebra ℂ E₂]
    [Ring E] [Algebra ℂ E] (ι₂ : E₂ →ₐ[ℂ] E) (α β : DiffForm n₂ E₂) :
    formMul (formEmbedRight (n₁ := n₁) ι₂ α) (formEmbedRight (n₁ := n₁) ι₂ β) =
      formEmbedRight (n₁ := n₁) ι₂ (formMul α β) := by
  ext u
  simp only [formMul_apply, formEmbedRight]
  by_cases hu : ∀ x ∈ u, n₁ ≤ (x : ℕ)
  · rw [ite_eq_left hu, map_sum]
    let u₂ := u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn
    refine Finset.sum_bij
      (fun s _ ↦ s.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn)
      (fun s hs ↦ Finset.mem_powerset.mpr fun b hb ↦
        Finset.mem_preimage.mpr (Finset.mem_powerset.mp hs (Finset.mem_preimage.mp hb)))
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 : ∀ x ∈ s₁, n₁ ≤ (x : ℕ) := fun x hx ↦ hu x (Finset.mem_powerset.mp hs₁ hx)
        have h2 : ∀ x ∈ s₂, n₁ ≤ (x : ℕ) := fun x hx ↦ hu x (Finset.mem_powerset.mp hs₂ hx)
        rw [← map_preimage_natAdd h1, ← map_preimage_natAdd h2, heq])
      (fun s₂ hs₂ ↦ ⟨s₂.map (natAddEmb n₁ n₂),
        Finset.mem_powerset.mpr fun x hx ↦ by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
          exact Finset.mem_preimage.mp (Finset.mem_powerset.mp hs₂ hb),
        preimage_natAdd_map s₂⟩)
      (fun s hs ↦ ?_)
    have hs1 : ∀ x ∈ s, n₁ ≤ (x : ℕ) := fun x hx ↦ hu x (Finset.mem_powerset.mp hs hx)
    have hsd1 : ∀ x ∈ u \ s, n₁ ≤ (x : ℕ) := fun x hx ↦ hu x (Finset.mem_sdiff.mp hx).1
    have hpre_sd : (u \ s).preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn =
        u₂ \ s.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn := by
      ext b; simp [u₂]
    rw [ite_eq_left hs1, ite_eq_left hsd1, map_smul, map_mul]
    have hsign : extSign s (u \ s) = extSign
        (s.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn)
        ((u \ s).preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn) := by
      conv_lhs =>
        arg 1; rw [← map_preimage_natAdd hs1]
      conv_lhs =>
        arg 2; rw [← map_preimage_natAdd hsd1]
      exact extSign_map_strictMono (natAddEmb n₁ n₂) (fun a b h ↦ by simpa [natAddEmb] using h) _ _
    rw [hsign, hpre_sd]
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs1 : ∀ x ∈ s, n₁ ≤ (x : ℕ)
    · have hsd : ¬∀ x ∈ u \ s, n₁ ≤ (x : ℕ) := fun hsd1 ↦ hu fun x hx ↦
        if hxs : x ∈ s then hs1 x hxs else hsd1 x (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
      rw [ite_eq_right hsd, mul_zero, smul_zero]
    · rw [ite_eq_right hs1, zero_mul, smul_zero]

private lemma filter_lt_eq_of_sdiff_ge {n₁ n₂ : ℕ} {u s : Finset (Fin (n₁ + n₂))}
    (hs : s ∈ u.powerset) (h1 : ∀ x ∈ s, (x : ℕ) < n₁) (h2 : ∀ x ∈ u \ s, n₁ ≤ (x : ℕ)) :
    s = u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁) := by
  ext x
  simp only [Finset.mem_filter]
  refine ⟨fun hxs ↦ ⟨Finset.mem_powerset.mp hs hxs, h1 x hxs⟩, fun ⟨hxu, hlt⟩ ↦ ?_⟩
  by_contra hxs
  have := h2 x (Finset.mem_sdiff.mpr ⟨hxu, hxs⟩); omega

private lemma filter_ge_eq_of_sdiff_lt {n₁ n₂ : ℕ} {u s : Finset (Fin (n₁ + n₂))}
    (hs : s ∈ u.powerset) (h1 : ∀ x ∈ s, n₁ ≤ (x : ℕ)) (h2 : ∀ x ∈ u \ s, (x : ℕ) < n₁) :
    s = u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ)) := by
  ext x
  simp only [Finset.mem_filter]
  refine ⟨fun hxs ↦ ⟨Finset.mem_powerset.mp hs hxs, h1 x hxs⟩, fun ⟨hxu, hge⟩ ↦ ?_⟩
  by_contra hxs
  have := h2 x (Finset.mem_sdiff.mpr ⟨hxu, hxs⟩); omega

private lemma formEmbedLeft_mul_formEmbedRight_apply {n₁ n₂ : ℕ} {E₁ E₂ E : Type*}
    [Ring E₁] [Algebra ℂ E₁] [Ring E₂] [Algebra ℂ E₂] [Ring E] [Algebra ℂ E]
    (ι₁ : E₁ →ₐ[ℂ] E) (ι₂ : E₂ →ₐ[ℂ] E) (α : DiffForm n₁ E₁) (β : DiffForm n₂ E₂)
    (u : Finset (Fin (n₁ + n₂))) :
    formMul (formEmbedLeft (n₂ := n₂) ι₁ α) (formEmbedRight (n₁ := n₁) ι₂ β) u =
      ι₁ (α (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn)) *
        ι₂ (β (u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn)) := by
  let uL := u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁)
  let uR := u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ))
  have huL_all : ∀ x ∈ uL, (x : ℕ) < n₁ := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have huR_all : ∀ x ∈ uR, n₁ ≤ (x : ℕ) := fun x hx ↦ (Finset.mem_filter.mp hx).2
  simp only [formMul_apply]
  rw [Finset.sum_eq_single uL]
  · rw [split_sdiff_filter_lt]
    simp only [formEmbedLeft, formEmbedRight]
    rw [ite_eq_left huL_all, ite_eq_left huR_all,
      split_filter_preimage_left, split_filter_preimage_right]
    have hsign : extSign uL uR = 1 := by
      rw [← map_preimage_castAdd huL_all, ← map_preimage_natAdd huR_all]
      exact extSign_castAdd_natAdd _ _
    rw [hsign, one_smul]
  · intro s hs hne
    simp only [formEmbedLeft, formEmbedRight]
    by_cases h1 : ∀ x ∈ s, (x : ℕ) < n₁
    · have h2 : ¬∀ x ∈ u \ s, n₁ ≤ (x : ℕ) := fun h2 ↦ hne (filter_lt_eq_of_sdiff_ge hs h1 h2)
      rw [ite_eq_right h2, mul_zero, smul_zero]
    · rw [ite_eq_right h1, zero_mul, smul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h

private lemma formEmbedRight_mul_formEmbedLeft {n₁ n₂ d₁ d₂ : ℕ} {E₁ E₂ E : Type*}
    [Ring E₁] [Algebra ℂ E₁] [Ring E₂] [Algebra ℂ E₂] [Ring E] [Algebra ℂ E]
    (ι₁ : E₁ →ₐ[ℂ] E) (ι₂ : E₂ →ₐ[ℂ] E) (hcomm : ∀ x y, ι₁ x * ι₂ y = ι₂ y * ι₁ x)
    {α : DiffForm n₁ E₁} {β : DiffForm n₂ E₂}
    (hα : IsHomogForm d₁ α) (hβ : IsHomogForm d₂ β) :
    formMul (formEmbedRight (n₁ := n₁) ι₂ β) (formEmbedLeft (n₂ := n₂) ι₁ α) =
      ((-1 : ℂ) ^ (d₁ * d₂)) •
        formMul (formEmbedLeft (n₂ := n₂) ι₁ α) (formEmbedRight (n₁ := n₁) ι₂ β) := by
  ext u
  rw [Pi.smul_apply, formEmbedLeft_mul_formEmbedRight_apply]
  let uL := u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁)
  let uR := u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ))
  have huL_all : ∀ x ∈ uL, (x : ℕ) < n₁ := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have huR_all : ∀ x ∈ uR, n₁ ≤ (x : ℕ) := fun x hx ↦ (Finset.mem_filter.mp hx).2
  simp only [formMul_apply]
  rw [Finset.sum_eq_single uR]
  · rw [split_sdiff_filter_ge]
    simp only [formEmbedLeft, formEmbedRight]
    rw [ite_eq_left huR_all, ite_eq_left huL_all,
      split_filter_preimage_left, split_filter_preimage_right]
    let s₁ := u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn
    let s₂ := u.preimage (Fin.natAdd n₁) (Fin.natAdd_injective n₂ n₁).injOn
    by_cases hc1 : s₁.card = d₁
    · by_cases hc2 : s₂.card = d₂
      · have hsign : extSign uR uL = (-1 : ℂ) ^ (d₁ * d₂) := by
          rw [← map_preimage_natAdd huR_all, ← map_preimage_castAdd huL_all,
            split_filter_preimage_left, split_filter_preimage_right,
            extSign_natAdd_castAdd, hc1, hc2]
        rw [hsign, hcomm]
      · rw [hβ s₂ hc2, map_zero, zero_mul, mul_zero, smul_zero, smul_zero]
    · rw [hα s₁ hc1, map_zero, mul_zero, zero_mul, smul_zero, smul_zero]
  · intro s hs hne
    simp only [formEmbedLeft, formEmbedRight]
    by_cases h1 : ∀ x ∈ s, n₁ ≤ (x : ℕ)
    · have h2 : ¬∀ x ∈ u \ s, (x : ℕ) < n₁ := fun h2 ↦ hne (filter_ge_eq_of_sdiff_lt hs h1 h2)
      rw [ite_eq_right h2, mul_zero, smul_zero]
    · rw [ite_eq_right h1, zero_mul, smul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h

private lemma formTr_formEmbedLeft_mul_formEmbedRight {n₁ n₂ : ℕ} {E₁ E₂ E : Type*}
    [Ring E₁] [Algebra ℂ E₁] [Ring E₂] [Algebra ℂ E₂] [Ring E] [Algebra ℂ E]
    (S₁ : SmoothTraceAlg n₁ E₁) (S₂ : SmoothTraceAlg n₂ E₂)
    (S : SmoothTraceAlg (n₁ + n₂) E) (ι₁ : E₁ →ₐ[ℂ] E) (ι₂ : E₂ →ₐ[ℂ] E)
    (htr : ∀ x y, S.tr (ι₁ x * ι₂ y) = S₁.tr x * S₂.tr y)
    (α : DiffForm n₁ E₁) (β : DiffForm n₂ E₂) :
    S.formTr (formMul (formEmbedLeft (n₂ := n₂) ι₁ α) (formEmbedRight (n₁ := n₁) ι₂ β)) =
      extWedge (extEmbedLeft (S₁.formTr α)) (extEmbedRight (S₂.formTr β)) := by
  ext u
  rw [SmoothTraceAlg.formTr_apply, formEmbedLeft_mul_formEmbedRight_apply, htr]
  let uL := u.filter (fun x : Fin (n₁ + n₂) ↦ (x : ℕ) < n₁)
  let uR := u.filter (fun x : Fin (n₁ + n₂) ↦ n₁ ≤ (x : ℕ))
  have huL_all : ∀ x ∈ uL, (x : ℕ) < n₁ := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have huR_all : ∀ x ∈ uR, n₁ ≤ (x : ℕ) := fun x hx ↦ (Finset.mem_filter.mp hx).2
  symm
  simp only [extWedge_apply]
  rw [Finset.sum_eq_single uL]
  · rw [split_sdiff_filter_lt]
    simp only [extEmbedLeft, extEmbedRight, SmoothTraceAlg.formTr_apply]
    rw [ite_eq_left huL_all, ite_eq_left huR_all,
      split_filter_preimage_left, split_filter_preimage_right]
    have hsign : extSign uL uR = 1 := by
      rw [← map_preimage_castAdd huL_all, ← map_preimage_natAdd huR_all]
      exact extSign_castAdd_natAdd _ _
    rw [hsign, one_mul]
  · intro s hs hne
    simp only [extEmbedLeft, extEmbedRight]
    by_cases h1 : ∀ x ∈ s, (x : ℕ) < n₁
    · have h2 : ¬∀ x ∈ u \ s, n₁ ≤ (x : ℕ) := fun h2 ↦ hne (filter_lt_eq_of_sdiff_ge hs h1 h2)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h

/-- Idempotent identities for `P = formOf0 p` and `dP = S.formDiff P`:
`P · dP = dP · (1 - P)`, `P` commutes with `(dP)^2`, and `P · dP · P = 0`. -/
lemma SmoothTraceAlg.formOf0_idemp_comm_diff_sq {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p : E} (hp : p * p = p) :
    formMul (formOf0 p) (S.formDiff (formOf0 p)) =
      formMul (S.formDiff (formOf0 p)) (formOf0 (1 - p)) ∧
    formMul (formOf0 p) (formPow (S.formDiff (formOf0 p)) 2) =
      formMul (formPow (S.formDiff (formOf0 p)) 2) (formOf0 p) ∧
    formMul (formMul (formOf0 p) (S.formDiff (formOf0 p))) (formOf0 p) = 0 := by
  have hdp : S.formDiff (formOf0 p) =
      formMul (S.formDiff (formOf0 p)) (formOf0 p) +
        formMul (formOf0 p) (S.formDiff (formOf0 p)) := by
    have h1 := S.formDiff_mul (isHomogForm_of0 p) (formOf0 p)
    rw [← formOf0_mul, hp, pow_zero, one_smul] at h1
    exact h1
  have hzero : formMul (formMul (formOf0 p) (S.formDiff (formOf0 p))) (formOf0 p) = 0 := by
    have h1 := congrArg (fun α ↦ formMul (formOf0 p) (formMul α (formOf0 p))) hdp
    simp only [formMul_add_left, formMul_add_right, formMul_assoc, ← formOf0_mul, hp] at h1
    rw [← formMul_assoc (formOf0 p) (formOf0 p), ← formOf0_mul, hp] at h1
    have h2 := congrArg (fun z ↦ z - formMul (formOf0 p) (formMul (S.formDiff (formOf0 p))
      (formOf0 p))) h1
    rw [formMul_assoc]
    simpa using h2.symm
  have h1 : formMul (formOf0 p) (S.formDiff (formOf0 p)) =
      formMul (S.formDiff (formOf0 p)) (formOf0 (1 - p)) := by
    rw [formOf0_sub, formMul_sub_right, ← formOne_def, formMul_one_right]
    exact eq_sub_of_add_eq' hdp.symm
  have h2 : formMul (formOf0 p) (formPow (S.formDiff (formOf0 p)) 2) =
      formMul (formPow (S.formDiff (formOf0 p)) 2) (formOf0 p) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, ← formMul_assoc, h1,
      formMul_assoc]
    have h1' : formMul (formOf0 (1 - p)) (S.formDiff (formOf0 p)) =
        formMul (S.formDiff (formOf0 p)) (formOf0 p) := by
      rw [formOf0_sub, formMul_sub_left, ← formOne_def, formMul_one_left]
      exact (eq_sub_of_add_eq hdp.symm).symm
    rw [h1', ← formMul_assoc]
  exact ⟨h1, h2, hzero⟩

private lemma formPow_add_comm_binom {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    {α β : DiffForm n E} (hcomm : formMul β α = formMul α β) (r : ℕ) :
    formPow (α + β) r = ∑ j ∈ Finset.range (r + 1),
      ((Nat.choose r j : ℂ)) • formMul (formPow α j) (formPow β (r - j)) := by
  induction r with
  | zero => simp [formPow_zero, formMul_one_left]
  | succ r ih =>
    rw [formPow_succ, ih, formMul_add_right, formMul_sum_left, formMul_sum_left]
    have h1 : ∑ j ∈ Finset.range (r + 1),
        formMul (((Nat.choose r j : ℂ)) • formMul (formPow α j) (formPow β (r - j))) α =
        ∑ j ∈ Finset.range (r + 1),
          ((Nat.choose r j : ℂ)) • formMul (formPow α (j + 1)) (formPow β (r - j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [formMul_smul_left]
      congr 1
      have hcomm_b : ∀ m, formMul (formPow β m) α = formMul α (formPow β m) := fun m ↦ by
        induction m with
        | zero => rw [formPow_zero, formMul_one_left, formMul_one_right]
        | succ m ihm =>
          rw [formPow_succ, formMul_assoc, hcomm, ← formMul_assoc, ihm, formMul_assoc]
      rw [formMul_assoc, hcomm_b, ← formMul_assoc, ← formPow_succ]
    have h2 : ∑ j ∈ Finset.range (r + 1),
        formMul (((Nat.choose r j : ℂ)) • formMul (formPow α j) (formPow β (r - j))) β =
        ∑ j ∈ Finset.range (r + 1),
          ((Nat.choose r j : ℂ)) • formMul (formPow α j) (formPow β (r + 1 - j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [formMul_smul_left, formMul_assoc, ← formPow_succ, Nat.sub_add_comm hjr]
    rw [h1, h2]
    let f : ℕ → DiffForm n E := fun j ↦ formMul (formPow α j) (formPow β (r + 1 - j))
    have hsum1 : ∑ j ∈ Finset.range (r + 1),
        ((Nat.choose r j : ℂ)) • formMul (formPow α (j + 1)) (formPow β (r - j)) =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℂ)) • f (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [f]
    have hsum2 : ∑ j ∈ Finset.range (r + 1),
        ((Nat.choose r j : ℂ)) • formMul (formPow α j) (formPow β (r + 1 - j)) =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℂ)) • f j := rfl
    rw [hsum1, hsum2, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.choose_zero_right]
    have hrearr : (∑ j ∈ Finset.range r, ((Nat.choose r j : ℂ)) • f (j + 1)) + f (r + 1) +
        ((∑ k ∈ Finset.range r, ((Nat.choose r (k + 1) : ℂ)) • f (k + 1)) + f 0) =
        (∑ j ∈ Finset.range r,
          (((Nat.choose r j : ℂ)) • f (j + 1) + ((Nat.choose r (j + 1) : ℂ)) • f (j + 1))) +
          f (r + 1) + f 0 := by
      rw [Finset.sum_add_distrib]; abel
    rw [hrearr]
    have hmid : ∑ j ∈ Finset.range r,
        (((Nat.choose r j : ℂ)) • f (j + 1) + ((Nat.choose r (j + 1) : ℂ)) • f (j + 1)) =
        ∑ j ∈ Finset.range r, ((Nat.choose (r + 1) (j + 1) : ℂ)) • f (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    rw [hmid]
    have hrhs : ∑ j ∈ Finset.range (r + 1 + 1), ((Nat.choose (r + 1) j : ℂ)) • f j =
        f 0 + ((∑ j ∈ Finset.range r, ((Nat.choose (r + 1) (j + 1) : ℂ)) • f (j + 1)) +
          f (r + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp [Nat.choose_self, Nat.choose_zero_right, add_comm, add_left_comm]
    rw [hrhs]
    abel

private lemma formPow_mul_exp {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (α : DiffForm n E) (a b : ℕ) :
    formPow (formPow α a) b = formPow α (a * b) := by
  induction b with
  | zero => simp [formPow_zero]
  | succ b ih => rw [formPow_succ, ih, ← formPow_add, Nat.mul_succ]

private lemma formPow_externalProd_even {n : ℕ} {E : Type*} [Ring E] [Algebra ℂ E]
    (S : SmoothTraceAlg n E) {p' q' : E} (hp : p' * p' = p') (hq : q' * q' = q')
    (hPQ_comm : formMul (formOf0 (n := n) q') (formOf0 (n := n) p') =
      formMul (formOf0 (n := n) p') (formOf0 (n := n) q'))
    (hQ_dP : formMul (formOf0 (n := n) q') (S.formDiff (formOf0 (n := n) p')) =
      formMul (S.formDiff (formOf0 (n := n) p')) (formOf0 (n := n) q'))
    (hP_dQ : formMul (S.formDiff (formOf0 (n := n) q')) (formOf0 (n := n) p') =
      formMul (formOf0 (n := n) p') (S.formDiff (formOf0 (n := n) q')))
    (k : ℕ) :
    formMul (formOf0 (n := n) (p' * q'))
        (formPow (S.formDiff (formOf0 (n := n) (p' * q'))) (2 * k)) =
      formMul (formMul (formOf0 (n := n) p') (formOf0 (n := n) q'))
        (formPow (formPow (S.formDiff (formOf0 (n := n) p')) 2 +
          formPow (S.formDiff (formOf0 (n := n) q')) 2) k) := by
  let P : DiffForm n E := formOf0 p'
  let Q : DiffForm n E := formOf0 q'
  let dP : DiffForm n E := S.formDiff P
  let dQ : DiffForm n E := S.formDiff Q
  have hPQ : formMul Q P = formMul P Q := hPQ_comm
  have hQdP : formMul Q dP = formMul dP Q := hQ_dP
  have hPdQ : formMul dQ P = formMul P dQ := hP_dQ
  have hPP : formMul P P = P := by rw [← formOf0_mul, hp]
  have hQQ : formMul Q Q = Q := by rw [← formOf0_mul, hq]
  have hdP2_comm_Q : formMul Q (formPow dP 2) = formMul (formPow dP 2) Q := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, ← formMul_assoc, hQdP,
      formMul_assoc, hQdP, ← formMul_assoc]
  have hdQ2_comm_P : formMul (formPow dQ 2) P = formMul P (formPow dQ 2) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, formMul_assoc, hPdQ,
      ← formMul_assoc, hPdQ, formMul_assoc]
  obtain ⟨_, hP_dP2_raw, hPdPP_raw⟩ := S.formOf0_idemp_comm_diff_sq hp
  obtain ⟨_, hQ_dQ2_raw, hQdQQ_raw⟩ := S.formOf0_idemp_comm_diff_sq hq
  have hP_dP2 : formMul P (formPow dP 2) = formMul (formPow dP 2) P := hP_dP2_raw
  have hQ_dQ2 : formMul Q (formPow dQ 2) = formMul (formPow dQ 2) Q := hQ_dQ2_raw
  have hPdPP : formMul (formMul P dP) P = 0 := hPdPP_raw
  have hQdQQ : formMul (formMul Q dQ) Q = 0 := hQdQQ_raw
  have hdPQ : S.formDiff (formOf0 (p' * q')) = formMul dP Q + formMul P dQ := by
    rw [formOf0_mul, S.formDiff_mul (isHomogForm_of0 p') (formOf0 q'), pow_zero, one_smul]
  have hstep : formMul (formMul P Q) (formPow (S.formDiff (formOf0 (p' * q'))) 2) =
      formMul (formMul P Q) (formPow dP 2 + formPow dQ 2) := by
    have hsq : formPow (S.formDiff (formOf0 (p' * q'))) 2 =
        formMul (formMul dP Q) (formMul dP Q) + formMul (formMul dP Q) (formMul P dQ) +
        formMul (formMul P dQ) (formMul dP Q) + formMul (formMul P dQ) (formMul P dQ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, hdPQ,
        formMul_add_left, formMul_add_right, formMul_add_right]
      abel
    rw [hsq]
    simp only [formMul_add_right]
    have h1 : formMul (formMul P Q) (formMul (formMul dP Q) (formMul dP Q)) =
        formMul (formMul P Q) (formPow dP 2) := by
      have h1a : formMul (formMul dP Q) (formMul dP Q) = formMul (formPow dP 2) Q := by
        calc formMul (formMul dP Q) (formMul dP Q)
            = formMul dP (formMul (formMul Q dP) Q) := by simp only [formMul_assoc]
          _ = formMul dP (formMul dP (formMul Q Q)) := by rw [hQdP]; simp only [formMul_assoc]
          _ = formMul (formPow dP 2) Q := by
                rw [hQQ, ← formMul_assoc, show formMul dP dP = formPow dP 2 by
                  rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one]]
      rw [h1a, ← formMul_assoc, formMul_assoc P Q (formPow dP 2), hdP2_comm_Q,
        ← formMul_assoc, formMul_assoc (formMul P (formPow dP 2)) Q Q, hQQ,
        formMul_assoc P (formPow dP 2) Q, ← hdP2_comm_Q, ← formMul_assoc]
    have h4 : formMul (formMul P Q) (formMul (formMul P dQ) (formMul P dQ)) =
        formMul (formMul P Q) (formPow dQ 2) := by
      have h4a : formMul (formMul P dQ) (formMul P dQ) = formMul P (formPow dQ 2) := by
        calc formMul (formMul P dQ) (formMul P dQ)
            = formMul (formMul P (formMul dQ P)) dQ := by simp only [formMul_assoc]
          _ = formMul (formMul (formMul P P) dQ) dQ := by rw [hPdQ]; simp only [formMul_assoc]
          _ = formMul P (formPow dQ 2) := by
                rw [hPP, formMul_assoc, show formMul dQ dQ = formPow dQ 2 by
                  rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one]]
      rw [h4a, ← formMul_assoc, formMul_assoc P Q P, hPQ, ← formMul_assoc, hPP, formMul_assoc]
    have h2 : formMul (formMul P Q) (formMul (formMul dP Q) (formMul P dQ)) = 0 := by
      calc formMul (formMul P Q) (formMul (formMul dP Q) (formMul P dQ))
          = formMul P (formMul (formMul Q dP) (formMul (formMul Q P) dQ)) := by
              simp only [formMul_assoc]
        _ = formMul (formMul (formMul P dP) P) (formMul (formMul Q Q) dQ) := by
              rw [hQdP, hPQ]
              simp only [formMul_assoc]
              rw [← formMul_assoc Q P, hPQ]
              simp only [formMul_assoc]
        _ = 0 := by rw [hPdPP, formMul_zero_left]
    have h3 : formMul (formMul P Q) (formMul (formMul P dQ) (formMul dP Q)) = 0 := by
      calc formMul (formMul P Q) (formMul (formMul P dQ) (formMul dP Q))
          = formMul (formMul P (formMul (formMul Q P) dQ)) (formMul dP Q) := by
              simp only [formMul_assoc]
        _ = formMul (formMul P P) (formMul (formMul Q dQ) (formMul dP Q)) := by
              rw [hPQ]; simp only [formMul_assoc]
        _ = formMul (formMul P P) (formMul (formMul (formMul Q dQ) Q) dP) := by
              rw [← hQdP, ← formMul_assoc (formMul Q dQ) Q dP]
        _ = 0 := by rw [hQdQQ, formMul_zero_left, formMul_zero_right]
    rw [h1, h2, h3, h4, add_zero, add_zero]
  have hPQ_comm_sum : formMul (formMul P Q) (formPow dP 2 + formPow dQ 2) =
      formMul (formPow dP 2 + formPow dQ 2) (formMul P Q) := by
    rw [formMul_add_right, formMul_add_left]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [formMul_assoc, hdP2_comm_Q, ← formMul_assoc, hP_dP2, formMul_assoc]
    · rw [formMul_assoc, hQ_dQ2, ← formMul_assoc, ← hdQ2_comm_P, formMul_assoc]
  have hPQ_comm_pow : ∀ m : ℕ, formMul (formMul P Q) (formPow (formPow dP 2 + formPow dQ 2) m) =
      formMul (formPow (formPow dP 2 + formPow dQ 2) m) (formMul P Q) := fun m ↦ by
    induction m with
    | zero => rw [formPow_zero, formMul_one_left, formMul_one_right]
    | succ m ihm =>
      rw [formPow_succ, ← formMul_assoc, ihm, formMul_assoc, hPQ_comm_sum, ← formMul_assoc]
  have hmain : ∀ m : ℕ,
      formMul (formMul P Q) (formPow (S.formDiff (formOf0 (p' * q'))) (2 * m)) =
        formMul (formMul P Q) (formPow (formPow dP 2 + formPow dQ 2) m) := fun m ↦ by
    induction m with
    | zero => simp [formPow_zero]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, formPow_add, ← formMul_assoc, ih,
        hPQ_comm_pow m, formMul_assoc, hstep, ← formMul_assoc, ← hPQ_comm_pow m,
        formMul_assoc, ← formPow_succ]
  have h0 : formOf0 (n := n) (p' * q') = formMul P Q := formOf0_mul p' q'
  rw [show formMul (formOf0 (n := n) (p' * q'))
      (formPow (S.formDiff (formOf0 (n := n) (p' * q'))) (2 * k)) =
      formMul (formMul P Q) (formPow (S.formDiff (formOf0 (p' * q'))) (2 * k)) by rw [h0]]
  exact hmain k

private lemma chernDeg_externalProd {n₁ n₂ : ℕ} {E₁ E₂ E : Type*}
    [Ring E₁] [Algebra ℂ E₁] [Ring E₂] [Algebra ℂ E₂] [Ring E] [Algebra ℂ E]
    (S₁ : SmoothTraceAlg n₁ E₁) (S₂ : SmoothTraceAlg n₂ E₂)
    (S : SmoothTraceAlg (n₁ + n₂) E)
    (ι₁ : E₁ →ₐ[ℂ] E) (ι₂ : E₂ →ₐ[ℂ] E)
    (hcomm : ∀ x y, ι₁ x * ι₂ y = ι₂ y * ι₁ x)
    (hd₁_left : ∀ (a : Fin n₁) (x : E₁), S.deriv (Fin.castAdd n₂ a) (ι₁ x) = ι₁ (S₁.deriv a x))
    (hd₁_right : ∀ (b : Fin n₂) (x : E₁), S.deriv (Fin.natAdd n₁ b) (ι₁ x) = 0)
    (hd₂_left : ∀ (a : Fin n₁) (y : E₂), S.deriv (Fin.castAdd n₂ a) (ι₂ y) = 0)
    (hd₂_right : ∀ (b : Fin n₂) (y : E₂), S.deriv (Fin.natAdd n₁ b) (ι₂ y) = ι₂ (S₂.deriv b y))
    (htr : ∀ x y, S.tr (ι₁ x * ι₂ y) = S₁.tr x * S₂.tr y)
    {p : E₁} {q : E₂} (hp : p * p = p) (hq : q * q = q) (r : ℕ) :
    S.chernDeg r (ι₁ p * ι₂ q) =
      ∑ j ∈ Finset.range (r + 1),
        extWedge (extEmbedLeft (S₁.chernDeg j p)) (extEmbedRight (S₂.chernDeg (r - j) q)) := by
  let P : DiffForm (n₁ + n₂) E := formOf0 (ι₁ p)
  let Q : DiffForm (n₁ + n₂) E := formOf0 (ι₂ q)
  let dP : DiffForm (n₁ + n₂) E := S.formDiff P
  let dQ : DiffForm (n₁ + n₂) E := S.formDiff Q
  have hP_emb : P = formEmbedLeft (n₂ := n₂) ι₁ (formOf0 p) := (formEmbedLeft_of0 ι₁ p).symm
  have hQ_emb : Q = formEmbedRight (n₁ := n₁) ι₂ (formOf0 q) := (formEmbedRight_of0 ι₂ q).symm
  have hdP_emb : dP = formEmbedLeft (n₂ := n₂) ι₁ (S₁.formDiff (formOf0 p)) :=
    formEmbedLeft_diff_of0 S₁ S ι₁ hd₁_left hd₁_right p
  have hdQ_emb : dQ = formEmbedRight (n₁ := n₁) ι₂ (S₂.formDiff (formOf0 q)) :=
    formEmbedRight_diff_of0 S₂ S ι₂ hd₂_left hd₂_right q
  have hP_idem : ι₁ p * ι₁ p = ι₁ p := by rw [← map_mul, hp]
  have hQ_idem : ι₂ q * ι₂ q = ι₂ q := by rw [← map_mul, hq]
  have hPQ_comm : formMul Q P = formMul P Q := by
    rw [hP_emb, hQ_emb,
      formEmbedRight_mul_formEmbedLeft ι₁ ι₂ hcomm (isHomogForm_of0 p) (isHomogForm_of0 q)]
    simp
  have hQ_dP : formMul Q dP = formMul dP Q := by
    rw [hdP_emb, hQ_emb,
      formEmbedRight_mul_formEmbedLeft ι₁ ι₂ hcomm
        (S₁.isHomogForm_diff (isHomogForm_of0 p)) (isHomogForm_of0 q)]
    simp
  have hP_dQ : formMul dQ P = formMul P dQ := by
    rw [hP_emb, hdQ_emb,
      formEmbedRight_mul_formEmbedLeft ι₁ ι₂ hcomm
        (isHomogForm_of0 p) (S₂.isHomogForm_diff (isHomogForm_of0 q))]
    simp
  have hdQ_dP : formMul dQ dP = -formMul dP dQ := by
    rw [hdP_emb, hdQ_emb,
      formEmbedRight_mul_formEmbedLeft ι₁ ι₂ hcomm
        (S₁.isHomogForm_diff (isHomogForm_of0 p)) (S₂.isHomogForm_diff (isHomogForm_of0 q))]
    simp
  have hdP2_comm_Q : formMul Q (formPow dP 2) = formMul (formPow dP 2) Q := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, ← formMul_assoc, hQ_dP,
      formMul_assoc, hQ_dP, ← formMul_assoc]
  have hdQ2_comm_dP2 : formMul (formPow dQ 2) (formPow dP 2) =
      formMul (formPow dP 2) (formPow dQ 2) := by
    have hdQ_dP2 : formMul dQ (formPow dP 2) = formMul (formPow dP 2) dQ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, ← formMul_assoc, hdQ_dP,
        formMul_neg_left, formMul_assoc, hdQ_dP, formMul_neg_right, neg_neg, ← formMul_assoc]
    rw [show (2 : ℕ) = 1 + 1 from rfl, formPow_succ, formPow_one, formMul_assoc, hdQ_dP2,
      ← formMul_assoc, hdQ_dP2, formMul_assoc]
  have heven : formMul (formOf0 (ι₁ p * ι₂ q))
        (formPow (S.formDiff (formOf0 (ι₁ p * ι₂ q))) (2 * r)) =
      formMul (formMul P Q) (formPow (formPow dP 2 + formPow dQ 2) r) :=
    formPow_externalProd_even S hP_idem hQ_idem hPQ_comm hQ_dP hP_dQ r
  have hbin : formPow (formPow dP 2 + formPow dQ 2) r =
      ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℂ)) •
        formMul (formPow dP (2 * j)) (formPow dQ (2 * (r - j))) := by
    rw [formPow_add_comm_binom hdQ2_comm_dP2 r]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [formPow_mul_exp, formPow_mul_exp]
  have hdP_pow : ∀ k, formPow dP k =
      formEmbedLeft (n₂ := n₂) ι₁ (formPow (S₁.formDiff (formOf0 p)) k) := fun k ↦ by
    induction k with
    | zero =>
      rw [formPow_zero, formPow_zero, formOne_def, formOne_def, formEmbedLeft_of0, map_one]
    | succ k ihk => rw [formPow_succ, formPow_succ, ihk, hdP_emb, formEmbedLeft_mul]
  have hdQ_pow : ∀ k, formPow dQ k =
      formEmbedRight (n₁ := n₁) ι₂ (formPow (S₂.formDiff (formOf0 q)) k) := fun k ↦ by
    induction k with
    | zero =>
      rw [formPow_zero, formPow_zero, formOne_def, formOne_def, formEmbedRight_of0, map_one]
    | succ k ihk => rw [formPow_succ, formPow_succ, ihk, hdQ_emb, formEmbedRight_mul]
  have hch : S.formTr (formMul (formOf0 (ι₁ p * ι₂ q))
        (formPow (S.formDiff (formOf0 (ι₁ p * ι₂ q))) (2 * r))) =
      ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℂ)) •
        extWedge (extEmbedLeft (S₁.formTr (formMul (formOf0 p)
          (formPow (S₁.formDiff (formOf0 p)) (2 * j)))))
          (extEmbedRight (S₂.formTr (formMul (formOf0 q)
            (formPow (S₂.formDiff (formOf0 q)) (2 * (r - j)))))) := by
    rw [heven, hbin, formMul_sum_right, S.formTr_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [formMul_smul_right, S.formTr_smul]
    congr 1
    have hQdP2j : ∀ m, formMul Q (formPow dP (2 * m)) = formMul (formPow dP (2 * m)) Q := fun m ↦ by
      induction m with
      | zero => simp [formPow_zero, formMul_one_left, formMul_one_right]
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, formPow_add, ← formMul_assoc, ihm,
          formMul_assoc, hdP2_comm_Q, ← formMul_assoc]
    have hfactor : formMul (formMul P Q) (formMul (formPow dP (2 * j)) (formPow dQ (2 * (r - j)))) =
        formMul (formEmbedLeft (n₂ := n₂) ι₁
          (formMul (formOf0 p) (formPow (S₁.formDiff (formOf0 p)) (2 * j))))
          (formEmbedRight (n₁ := n₁) ι₂
            (formMul (formOf0 q) (formPow (S₂.formDiff (formOf0 q)) (2 * (r - j))))) := by
      rw [← formEmbedLeft_mul, ← formEmbedRight_mul, ← hP_emb, ← hQ_emb, ← hdP_pow, ← hdQ_pow]
      calc formMul (formMul P Q) (formMul (formPow dP (2 * j)) (formPow dQ (2 * (r - j))))
          = formMul P (formMul (formMul Q (formPow dP (2 * j))) (formPow dQ (2 * (r - j)))) := by
              simp only [formMul_assoc]
        _ = formMul (formMul P (formPow dP (2 * j))) (formMul Q (formPow dQ (2 * (r - j)))) := by
              rw [hQdP2j j]; simp only [formMul_assoc]
    rw [hfactor, formTr_formEmbedLeft_mul_formEmbedRight S₁ S₂ S ι₁ ι₂ htr]
  ext u
  simp only [SmoothTraceAlg.chernDeg_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    hch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [extEmbedLeft_smul, extEmbedRight_smul, extWedge_smul_left, extWedge_smul_right]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hch_nat : (Nat.choose r j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ) =
      (r.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
  have hfr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfrj : ((r - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  have hpow_c : (2 * Real.pi * Complex.I) ^ r =
      (2 * Real.pi * Complex.I) ^ j * (2 * Real.pi * Complex.I) ^ (r - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjr]
  rw [hpow_c]
  field_simp [hfr, hfj, hfrj]
  rw [← hch_nat]; ring

/-- **External Tensor Product Multiplicativity**: given commuting embeddings `ι₁ : E₁ →ₐ[ℂ] E`
and `ι₂ : E₂ →ₐ[ℂ] E` splitting the `n₁ + n₂` derivations and factoring the trace, the Chern
character of `ι₁ p * ι₂ q` for idempotents `p, q` equals the wedge product of the embedded
Chern characters. -/
theorem SmoothTraceAlg.chernChar_externalProd {n₁ n₂ : ℕ} {E₁ E₂ E : Type*}
    [Ring E₁] [Algebra ℂ E₁] [Ring E₂] [Algebra ℂ E₂] [Ring E] [Algebra ℂ E]
    (S₁ : SmoothTraceAlg n₁ E₁) (S₂ : SmoothTraceAlg n₂ E₂)
    (S : SmoothTraceAlg (n₁ + n₂) E)
    (ι₁ : E₁ →ₐ[ℂ] E) (ι₂ : E₂ →ₐ[ℂ] E)
    (hcomm : ∀ x y, ι₁ x * ι₂ y = ι₂ y * ι₁ x)
    (hd₁_left : ∀ (a : Fin n₁) (x : E₁), S.deriv (Fin.castAdd n₂ a) (ι₁ x) = ι₁ (S₁.deriv a x))
    (hd₁_right : ∀ (b : Fin n₂) (x : E₁), S.deriv (Fin.natAdd n₁ b) (ι₁ x) = 0)
    (hd₂_left : ∀ (a : Fin n₁) (y : E₂), S.deriv (Fin.castAdd n₂ a) (ι₂ y) = 0)
    (hd₂_right : ∀ (b : Fin n₂) (y : E₂), S.deriv (Fin.natAdd n₁ b) (ι₂ y) = ι₂ (S₂.deriv b y))
    (htr : ∀ x y, S.tr (ι₁ x * ι₂ y) = S₁.tr x * S₂.tr y)
    {p : E₁} {q : E₂} (hp : p * p = p) (hq : q * q = q) :
    S.chernChar (ι₁ p * ι₂ q) =
      extWedge (extEmbedLeft (S₁.chernChar p)) (extEmbedRight (S₂.chernChar q)) := by
  have hdeg := chernDeg_externalProd S₁ S₂ S ι₁ ι₂ hcomm hd₁_left hd₁_right hd₂_left hd₂_right
    htr hp hq
  ext u
  rw [SmoothTraceAlg.chernChar_def, SmoothTraceAlg.chernChar_def, SmoothTraceAlg.chernChar_def,
    extEmbedLeft_sum, extEmbedRight_sum, extWedge_sum_left]
  simp_rw [extWedge_sum_right]
  have hvanL : ∀ r : ℕ, n₁ / 2 + 1 ≤ r → S₁.chernDeg r p = 0 := fun r hr ↦ by
    ext s; exact S₁.chernDeg_eq_zero_of_ne_card r p (by
      have hle : s.card ≤ n₁ := by simpa using s.card_le_univ
      omega)
  have hvanR : ∀ r : ℕ, n₂ / 2 + 1 ≤ r → S₂.chernDeg r q = 0 := fun r hr ↦ by
    ext s; exact S₂.chernDeg_eq_zero_of_ne_card r q (by
      have hle : s.card ≤ n₂ := by simpa using s.card_le_univ
      omega)
  have hvanW : ∀ j k : ℕ, (n₁ + n₂) / 2 + 1 ≤ j + k →
      extWedge (extEmbedLeft (S₁.chernDeg j p)) (extEmbedRight (S₂.chernDeg k q)) = 0 := by
    intro j k hjk
    by_cases hj : n₁ / 2 + 1 ≤ j
    · rw [hvanL j hj, extEmbedLeft_zero, extWedge_zero_left]
    · have hk : n₂ / 2 + 1 ≤ k := by omega
      rw [hvanR k hk, extEmbedRight_zero, extWedge_zero_right]
  simp only [hdeg, Finset.sum_apply]
  let g : ℕ × ℕ → ℂ := fun ab ↦
    extWedge (extEmbedLeft (S₁.chernDeg ab.1 p)) (extEmbedRight (S₂.chernDeg ab.2 q)) u
  let R := (n₁ + n₂) / 2 + 1
  have h1 : ∑ r ∈ Finset.range R, ∑ j ∈ Finset.range (r + 1), g (j, r - j) =
      ∑ ab ∈ (Finset.range R ×ˢ Finset.range R).filter (fun ab ↦ ab.1 + ab.2 < R), g ab := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun qr _ ↦ (qr.2, qr.1 - qr.2))
      (fun qr hqr ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hqr
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
        have h1' : q₁.2 = q₂.2 := congrArg Prod.fst heq
        have h2' : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (heq_of_eq h1'))
      (fun ab hab ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        refine ⟨⟨ab.1 + ab.2, ab.1⟩, ?_, by ext <;> simp⟩
        simp only [Finset.mem_sigma, Finset.mem_range]; omega)
      (fun _ _ ↦ rfl)
  have h2 : ∑ ab ∈ (Finset.range R ×ˢ Finset.range R).filter (fun ab ↦ ab.1 + ab.2 < R), g ab =
      ∑ ab ∈ Finset.range R ×ˢ Finset.range R, g ab := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_
    simp only [Finset.mem_filter, hab, true_and, not_lt] at hnot
    simp [g, hvanW ab.1 ab.2 hnot]
  have h3 : ∑ ab ∈ Finset.range R ×ˢ Finset.range R, g ab =
      ∑ ab ∈ Finset.range (n₁ / 2 + 1) ×ˢ Finset.range (n₂ / 2 + 1), g ab := by
    refine (Finset.sum_subset ?_ fun ab hab hnot ↦ ?_).symm
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab ⊢
      exact ⟨by omega, by omega⟩
    · simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hnot
      by_cases h1' : ab.1 < n₁ / 2 + 1
      · have h2' : n₂ / 2 + 1 ≤ ab.2 := hnot h1'
        simp [g, hvanR ab.2 h2', extEmbedRight_zero, extWedge_zero_right]
      · push Not at h1'
        simp [g, hvanL ab.1 h1', extEmbedLeft_zero, extWedge_zero_left]
  calc ∑ r ∈ Finset.range R, ∑ j ∈ Finset.range (r + 1), g (j, r - j)
      = ∑ ab ∈ Finset.range (n₁ / 2 + 1) ×ˢ Finset.range (n₂ / 2 + 1), g ab := by rw [h1, h2, h3]
    _ = ∑ j ∈ Finset.range (n₁ / 2 + 1), ∑ k ∈ Finset.range (n₂ / 2 + 1), g (j, k) :=
          Finset.sum_product _ _ _

end SmoothTraceAlgebra

end CStarAlgebra
