# Lean 4 형식화

English: a Lean 4 (Mathlib) proof that the chromatic number of ℝ⁴ with the 24-cell norm is 16.
Main theorem: `Chi16.R4_chromaticNumber : R4.chromaticNumber = 16` in `Chi16/RealUpper.lean`.
It uses one `native_decide` (the run of the verified checker on the 96 certificates); everything else is checked by the kernel.

## 증명된 정리

```lean
-- ℝ⁴, 24-cell 노름:  norm24 x = (i < j 에 대한 |x_i| + |x_j| 의 최댓값) / 4
def R4 : SimpleGraph (Fin 4 → ℝ) where Adj x y := norm24 (x - y) = 1

theorem R4_chromaticNumber  : R4.chromaticNumber = 16     -- 주정리
theorem R4_not_colorable_15 : ¬ R4.Colorable 15            -- 아래쪽 (새 부분)
theorem R4_colorable_16     : R4.Colorable 16              -- 위쪽 (기존 결과를 형식화)

-- 정수 격자 ℤ⁴ 위의 같은 그래프
theorem chromaticNumber_Gz  : Gz.chromaticNumber = 16
-- 회피 집합의 밀도는 1/(15 + 1/720000) 이하 (상자 꼴로 서술)
theorem Avoid.density ...
```

채색수는 보통의 채색수다(가측 조건 없음). 가측 채색수에 대한 진술은 형식화하지 않았다.

## 빌드

```
lake exe cache get     # Mathlib 캐시
lake build             # 약 2분 30초 (2코어)
```

Lean `v4.37.0-rc2`, Mathlib 리비전 `f5b7d335d253ead4ba240b0748f9eb3c2f4855a3` (`lean-toolchain`, `lake-manifest.json`에 고정).

## 공리

`#print axioms Chi16.R4_chromaticNumber` 의 결과:

```
[propext, Classical.choice, Quot.sound, Chi16.certs_ok._native.native_decide.ax_1_1]
```

- 마지막 것이 `native_decide`다. `Chi16/Certs.lean`의 `certs_ok` 한 곳에서만 쓰며, "검사기가 96개 인증서를 모두 받아들인다"는
  계산 결과를 컴파일된 코드의 실행으로 받아들인다는 뜻이다. 검사기 자체의 건전성(`check_sound`)은 커널이 확인한 정리다.
- 위쪽 경계 `R4_colorable_16`과 나머지 유한 확인(클릭 목록, 이웃 크기 25/40/51/60, 칸 중심 표)은 `native_decide` 없이
  `decide +kernel`로 통과한다.

## 재검사

툴체인에 든 `leanchecker`(만들어진 선언을 커널로 다시 확인하는 도구)로 모듈 12개를 하나씩 다시 확인했고 모두 통과했다.

```
lake env leanchecker Chi16.Basic      # Chi16.Box, …, Chi16.RealUpper 도 같은 식으로
```

`native_decide`가 남기는 공리는 이 도구에서도 공리로 취급된다. 곧 인증서 96개에 대한 검사기 실행까지 커널이 다시 계산하는 것은
아니다. 모듈을 한꺼번에 넘기면(`leanchecker Chi16`) 메모리 8GB로는 모자랐다.

검사기가 틀린 인증서를 거부하는지도 봤다. 0번 인증서에서 덮기 절 한 줄을 빼거나, 유도된 절의 부호 하나를 뒤집거나,
힌트 하나를 빼면 모두 `false`가 나온다. 0번 인증서를 1번 사면체 꼴에 넣어도 `false`다.

## 파일

| 파일 | 내용 |
|---|---|
| `Chi16/Basic.lean` | 점 `Pt`(정수 4좌표), `Le x k` (4N(x) ≤ k), `Par`, `Gen0`, `UnitV`, 생성원 목록 `G0`, (L1) |
| `Chi16/Structure.lean` | 클릭 열거 `cl`, 사면체 목록 `T0`, (L2) `cl_facts`; 회피 집합 `Avoid`, 덩어리 `clsL`, `Tet`, `NbC`, `Cov`와 구조 보조정리 |
| `Chi16/Sat.lean` | 절 증명 검사기(`check`)와 건전성 `check_sound`, 인증서 읽기 |
| `Chi16/Certs.lean` | 인증서 96개(`certs/`)를 넣고 `certs_ok`를 `native_decide`로 확인 |
| `Chi16/Defect.lean` | (L3) `Avoid.defect`: 사면체 덩어리마다 가까이에 덮이지 않는 점이 있다 |
| `Chi16/Box.lean` | 격자 상자와 그 원소 수 |
| `Chi16/Discharge.lean` | 방전 규칙 `pay`; 받는 양 `recv_ge`(≥ 15M+1), 내는 양 `pay_le`(≤ M) |
| `Chi16/Lower.lean` | 밀도 `Avoid.density`, 격자 그래프 `G`, `not_colorable_15` |
| `Chi16/Upper.lean` | 격자 위의 16색 칠하기 `Gz_colorable_16` |
| `Chi16/Main.lean` | `chromaticNumber_Gz`, `chromaticNumber_G` |
| `Chi16/Real.lean` | ℝ⁴의 노름과 그래프 `R4`, 격자의 매장, `R4_not_colorable_15` |
| `Chi16/RealUpper.lean` | ℝ⁴의 16색 칠하기(칸 중심의 존재 `exists_cell`), `R4_chromaticNumber` |
| `certs/c00.txt … c95.txt` | 사면체 꼴 96개 각각의 인증서 |
| `certgen/` | 인증서를 만든 프로그램 (증명의 일부가 아님) |

## 손증명과 다른 점

- **세는 논법을 방전으로 바꿨다.** 격자점마다 예산 M = 720000을 주고, 회피 집합의 점은 누구나 15M + 1 이상을 받고
  아무도 M보다 많이 내지 않음을 보인다. 그러면 k색 칠하기에서 (15M + 1)·n⁴ ≤ k·M·(n + 16)⁴이 모든 n에서 성립해야 하는데,
  k = 15, n = 10⁹에서 거짓이다. 상수가 달라서 밀도 경계는 1/(15 + 1/720000)이다(노트의 1/(15 + 1/848)보다 약함).
  채색수에는 차이가 없다.
- **(L3)의 영역을 노름으로 정했다.** "그래프 거리 3 이내" 대신 "덩어리의 어떤 점에서 4N ≤ 6"을 쓴다(같은 984점).
  변수는 `y v`(v가 사면체 덩어리의 점)와 `t v i`(v + T0[i]의 네 점이 모두 그런 점) 두 종류다.
- **인증서 형식.** 한 줄이 한 단계다. 1–5로 시작하는 줄은 원래 절(종류와 매개변수만 적고, 검사기가 계산으로 타당성을 확인),
  6으로 시작하는 줄은 유도된 절과 힌트(앞선 줄 번호)다. 유도된 절은 "절의 부정에서 시작해 힌트를 순서대로 단위 전파하면
  모순"일 때 받아들인다.

## 인증서 다시 만들기 (선택)

```
cd certgen
gcc -O2 -o rup2hints rup2hints.c
pip install python-sat
mkdir -p out && python3 mkcert.py 0 out glucose4     # 0번; 0..95 전부는 mkall.sh
```

`mkcert.py`가 CNF를 만들고, 풀이기가 낸 DRUP 증명을 `rup2hints`가 힌트 달린 형식으로 바꾼 뒤 필요한 절만 남긴다.
풀이기와 이 변환기는 신뢰 대상이 아니다. 결과 파일을 Lean 검사기가 다시 확인하기 때문이다.
