"""Query the repository's offline agent tool catalog. Output is a JSON array."""
import argparse
import json
from pathlib import Path


def main():
    root = Path(__file__).resolve().parents[1]
    entries = json.loads((root / "docs/tool_catalog.json").read_text(encoding="utf-8"))["entries"]
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("kind", "stage"):
        parser.add_argument("--" + field, choices=sorted({row[field] for row in entries}))
    parser.add_argument("--id", help="exact, case-sensitive catalog id")
    parser.add_argument("--query", default="", help="case-insensitive substring across record fields")
    args = parser.parse_args()
    filters = {"kind": args.kind, "stage": args.stage, "id": args.id}
    matches = [
        row for row in entries
        if all(value is None or row[field] == value for field, value in filters.items())
        and args.query.casefold() in json.dumps(row, ensure_ascii=False).casefold()
    ]
    print(json.dumps(matches, indent=2))


if __name__ == "__main__":
    main()
