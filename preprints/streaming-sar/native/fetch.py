"""Acquire upstream measurements by pinned URL and SHA-256, never replacing files."""
from pathlib import Path
from urllib.request import urlopen
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parent


def main(folder: Path) -> None:
    """Fetch absent records, then verify every file including existing copies."""
    folder.mkdir(parents=True,exist_ok=True)
    for source in ['sources.json','sandia.json']:
        for name,meta in json.loads((ROOT/source).read_text()).items():
            path = folder/name
            if path.exists():
                blob = path.read_bytes()
            else:
                with urlopen(meta['url'],timeout=120) as response:
                    blob = response.read()
            if len(blob)!=meta['bytes'] or hashlib.sha256(blob).hexdigest()!=meta['sha256']:
                raise ValueError(name)
            if not path.exists():
                with path.open('xb') as f:
                    f.write(blob)
            print(name,meta['sha256'])


if __name__=='__main__':
    main(Path(sys.argv[1]))
