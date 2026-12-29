import Target

-- Rotate the first vertex to zero. The common nonneighbors of the first
-- edge split into two residue classes, with every cross pair adjacent.
def Seven.hit (n d : ℕ) := 0 < d ∧ (d = 1 ∨ d+1 = n ∨ d%3 = 2)
def Seven.adj (n x y : ℕ) := Seven.hit n (max x y - min x y)
def Seven.rot (n a x : ℕ) := if a ≤ x then x-a else n-a+x

theorem Seven.sym (n x y : ℕ) : Seven.adj n x y ↔ Seven.adj n y x := by
  unfold Seven.adj
  rw [max_comm,min_comm]

theorem Seven.turn {n a x y : ℕ} (hn : n%3 = 1) (ha : a<n) (hx : x<n) (hy : y<n)
    (le : x ≤ y) :
    Seven.adj n (Seven.rot n a x) (Seven.rot n a y) ↔ Seven.adj n x y := by
  unfold Seven.adj Seven.rot
  rw [max_eq_right le,min_eq_left le]
  by_cases ax : a ≤ x
  · rw [ite_eq_left ax,ite_eq_left (ax.trans le),max_eq_right (by omega : x-a ≤ y-a),
      min_eq_left (by omega : x-a ≤ y-a),show y-a-(x-a) = y-x by omega]
  rw [ite_eq_right ax]
  by_cases ay : a ≤ y
  · rw [ite_eq_left ay,max_eq_left (by omega : y-a ≤ n-a+x),min_eq_right (by omega : y-a ≤ n-a+x)]
    unfold Seven.hit
    omega
  rw [ite_eq_right ay,max_eq_right (by omega : n-a+x ≤ n-a+y),min_eq_left (by omega : n-a+x ≤ n-a+y),
    show n-a+y-(n-a+x) = y-x by omega]

theorem Seven.rotate {n a x y : ℕ} (hn : n%3 = 1) (ha : a<n) (hx : x<n) (hy : y<n) :
    Seven.adj n (Seven.rot n a x) (Seven.rot n a y) ↔ Seven.adj n x y := by
  rcases le_total x y with le|le
  · exact Seven.turn hn ha hx hy le
  rw [Seven.sym,Seven.sym n x y]
  exact Seven.turn hn ha hy hx le

def Seven.cut (n b : ℕ) := if b = 1 then n else if b+1 = n then 0 else b

theorem Seven.side {n b x : ℕ} (hn : n%3 = 1) (hb : b<n) (hx : x<n)
    (edge : Seven.adj n 0 b) (h : ¬Seven.adj n 0 x) (g : ¬Seven.adj n b x) :
    0 < x ∧ (x%3 = 0 ∧ Seven.cut n b < x ∨ x%3 = 1 ∧ x < Seven.cut n b) := by
  simp only [Seven.adj,Seven.hit,max_eq_right (Nat.zero_le _),min_eq_left (Nat.zero_le _),
    Nat.sub_zero] at edge h g
  unfold Seven.cut
  split_ifs <;> omega

theorem Seven.cross {n b x y : ℕ} (hx : x<n) (hy : y<n)
    (a : 0 < x ∧ (x%3 = 0 ∧ b < x ∨ x%3 = 1 ∧ x < b))
    (d : 0 < y ∧ (y%3 = 0 ∧ b < y ∨ y%3 = 1 ∧ y < b)) :
    Seven.adj n x y ↔ x%3 ≠ y%3 := by
  unfold Seven.adj Seven.hit
  omega

theorem wishpool_solution : wishpool_target_prop := by
  rintro p hp ⟨f,_,path⟩
  let n := 3*p-2
  have hn : n%3 = 1 := by unfold n; omega
  let x := fun i : Fin 7 => Seven.rot n (f 0).val (f i).val
  have bound (i) : x i < n := by
    have a : (f 0).val < n := (f 0).isLt
    have b : (f i).val < n := (f i).isLt
    unfold x Seven.rot
    split <;> omega
  have edges (i j) : Seven.adj n (x i) (x j) ↔ i.val+1=j.val ∨ j.val+1=i.val :=
    (Seven.rotate hn (f 0).isLt (f i).isLt (f j).isLt).trans (path i j)
  have z : x 0 = 0 := by simp [x,Seven.rot]
  have edge : Seven.adj n 0 (x 1) := by rw [← z,edges]; decide
  have side (i : Fin 7) (hi : 3 ≤ i.val) :
      0 < x i ∧ (x i%3 = 0 ∧ Seven.cut n (x 1) < x i ∨ x i%3 = 1 ∧ x i < Seven.cut n (x 1)) := by
    refine Seven.side hn (bound 1) (bound i) edge ?_ ?_
    · rw [← z,edges]; simp; omega
    rw [edges]; simp; omega
  have diff (i j : Fin 7) (hi : 3 ≤ i.val) (hj : 3 ≤ j.val) :
      x i%3 ≠ x j%3 ↔ i.val+1=j.val ∨ j.val+1=i.val :=
    (Seven.cross (bound i) (bound j) (side i hi) (side j hj)).symm.trans (edges i j)
  have eq (i j : Fin 7) (hi : 3 ≤ i.val) (hj : 3 ≤ j.val)
      (gap : i.val+1 < j.val) : x i%3 = x j%3 := by
    by_contra h
    have := (diff i j hi hj).mp h
    omega
  exact ((diff 5 6 (by decide) (by decide)).mpr (by decide))
    ((eq 3 5 (by decide) (by decide) (by decide)).symm.trans
      (eq 3 6 (by decide) (by decide) (by decide)))
